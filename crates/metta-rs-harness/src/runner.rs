//! The single runner: execute a scenario under a backend, produce a record.

use std::panic::{self, AssertUnwindSafe};
use std::path::PathBuf;
use std::time::Instant;

use hyperon::metta::runner::modules::ModId;
use hyperon::metta::runner::Metta;
use hyperon::metta::text::SExprParser;
use hyperon_atom::Atom;
#[cfg(feature = "reducer")]
use hyperon_atom::VariableAtom;
use hyperon_space::Space;
use hyperon_space::SpaceMut;

use crate::backend::Backend;
use crate::outcome::{EvalOutcome, Metrics, RunRecord};
use crate::reducer_drive::TieredReducer;

/// Reducer work counters for a single run (0 for non-tiered backends).
#[derive(Debug, Default, Clone, Copy)]
struct ReducerStats {
    reducer_steps: u64,
    deopts: u64,
}

/// Extract a human-readable message from a panic payload.
fn panic_message(payload: Box<dyn std::any::Any + Send>) -> String {
    if let Some(s) = payload.downcast_ref::<&str>() {
        (*s).to_string()
    } else if let Some(s) = payload.downcast_ref::<String>() {
        s.clone()
    } else {
        "unknown panic".to_string()
    }
}

/// A unit of evaluable work, reproducible by `id`/`seed`.
pub trait Scenario {
    fn id(&self) -> &str;
    fn seed(&self) -> u64 {
        0
    }
    /// MeTTa source to load and evaluate. `!`-expressions produce results.
    fn source(&self) -> &str;
    /// Known result cardinality, when the scenario has ground truth.
    fn expected_count(&self) -> Option<usize> {
        None
    }
    /// Module-search working directory for `(import! ...)` resolution. `None`
    /// uses the process CWD (single-file programs need no imports).
    fn working_dir(&self) -> Option<PathBuf> {
        None
    }
}

/// A scenario built from a fixed MeTTa source string.
#[derive(Clone)]
pub struct SourceScenario {
    pub id: String,
    pub seed: u64,
    pub source: String,
    pub expected_count: Option<usize>,
    pub working_dir: Option<PathBuf>,
}

impl SourceScenario {
    pub fn new(id: impl Into<String>, source: impl Into<String>) -> Self {
        Self {
            id: id.into(),
            seed: 0,
            source: source.into(),
            expected_count: None,
            working_dir: None,
        }
    }

    /// Set the module-search working directory, so multi-file programs whose
    /// entry file `(import! ...)`s siblings resolve them relative to `dir`.
    pub fn with_working_dir(mut self, dir: impl Into<PathBuf>) -> Self {
        self.working_dir = Some(dir.into());
        self
    }
}

impl Scenario for SourceScenario {
    fn id(&self) -> &str {
        &self.id
    }
    fn seed(&self) -> u64 {
        self.seed
    }
    fn source(&self) -> &str {
        &self.source
    }
    fn expected_count(&self) -> Option<usize> {
        self.expected_count
    }
    fn working_dir(&self) -> Option<PathBuf> {
        self.working_dir.clone()
    }
}

/// Run `scenario` under `backend` and capture a normalized record.
///
/// The evaluation is panic-safe: a backend panic (e.g. the known GroundingSpace
/// `AtomIndex` panic on certain broad queries) is captured as an error outcome
/// rather than aborting the run. The `Metta` runner is created inside the
/// guarded closure, so a panic drops it and cannot contaminate later runs.
pub fn run(backend: Backend, scenario: &dyn Scenario) -> RunRecord {
    metta_rs::counters::reset();
    let start = Instant::now();
    let (outcome, reducer_stats) = panic::catch_unwind(AssertUnwindSafe(|| {
        let metta = backend.build_metta_with_workdir(scenario.working_dir().as_deref());
        let (mut outcome, stats) = if backend.uses_reducer() {
            evaluate_via_reducer(&metta, scenario.source(), backend)
        } else {
            let outcome = match metta.run(SExprParser::new(scenario.source())) {
                Ok(results) => EvalOutcome::from_results(results),
                Err(err) => EvalOutcome::error(err),
            };
            (outcome, ReducerStats::default())
        };
        // Capture the top-module space (defs + committed effects) for effect parity.
        outcome.space_atoms = capture_space_atoms(&metta);
        (outcome, stats)
    }))
    .unwrap_or_else(|payload| {
        (
            EvalOutcome::error(format!("panic: {}", panic_message(payload))),
            ReducerStats::default(),
        )
    });
    let wall_us = start.elapsed().as_micros() as u64;
    let counters = metta_rs::counters::snapshot();
    let p = metta_rs::counters::phase_timings();
    let result_count = outcome.result_count();
    RunRecord {
        backend,
        scenario_id: scenario.id().to_string(),
        seed: scenario.seed(),
        outcome,
        metrics: Metrics {
            wall_us,
            result_count,
            queries: counters.queries,
            candidates_visited: counters.candidates_visited,
            cand_unmatched: counters.cand_unmatched,
            reducer_steps: reducer_stats.reducer_steps,
            deopts: reducer_stats.deopts,
            relational_derives: counters.relational_derives,
            relational_incremental: counters.relational_incremental,
            relational_revised: counters.relational_revised,
            relational_tabled: counters.relational_tabled,
            relational_resolved: counters.relational_resolved,
            predicate_tabled: counters.predicate_tabled,
            memo_hits: counters.memo_hits,
            phases: crate::outcome::PhaseMetrics {
                parse_ns: p.parse_ns,
                load_ns: p.load_ns,
                reduce_ns: p.reduce_ns,
                query_ns: p.query_ns,
                codec_ns: p.codec_ns,
                atoms_inserted: p.atoms_inserted,
                match_atoms_calls: p.match_atoms_calls,
                interns: p.interns,
            },
        },
    }
}

/// Canonical sorted multiset of the top-module space's atoms (loaded defs plus
/// any committed effects), for effect/exactly-once parity across backends.
fn capture_space_atoms(metta: &Metta) -> Vec<String> {
    use std::borrow::Cow;
    let space = metta.module_space(ModId::TOP);
    let mut atoms: Vec<String> = Vec::new();
    let _ = space
        .borrow()
        .visit(&mut |atom: Cow<Atom>| atoms.push(crate::outcome::canonical_atom(&atom)));
    atoms.sort();
    atoms
}

/// Tiered-backend evaluation: load the scenario's definitions into the module
/// space and evaluate each `!`-bang via the [`TieredReducer`] (rather than
/// `Metta::run`). Mirrors the runner's two-token `!` protocol: a lone `!` atom
/// switches the next atom into interpret mode; everything else is a definition.
fn evaluate_via_reducer(
    metta: &Metta,
    source: &str,
    backend: Backend,
) -> (EvalOutcome, ReducerStats) {
    // Parse the whole script up front so the compiled program (TM-C) can be
    // built from all equations before any bang is evaluated.
    let mut atoms: Vec<Atom> = Vec::new();
    {
        let _t = metta_rs::counters::enter(metta_rs::counters::Phase::Parse);
        let tokenizer = metta.tokenizer().borrow();
        let mut parser = SExprParser::new(source);
        loop {
            match parser.parse(&tokenizer) {
                Ok(Some(atom)) => atoms.push(atom),
                Ok(None) => break,
                Err(err) => return (EvalOutcome::error(err), ReducerStats::default()),
            }
        }
    }

    let compile_enabled = matches!(backend, Backend::TieredCompiled);
    let tiered = build_tiered(metta, compile_enabled, &atoms);

    let bang_symbol = Atom::sym("!");
    let mut groups: Vec<Vec<Atom>> = Vec::new();
    let mut stats = ReducerStats::default();
    let mut interpret_next = false;

    for atom in atoms {
        if atom == bang_symbol {
            interpret_next = true;
        } else if interpret_next {
            interpret_next = false;
            stats.reducer_steps += 1;
            let _t = metta_rs::counters::enter(metta_rs::counters::Phase::Reduce);
            let outcome = tiered.evaluate(atom);
            if outcome.deopted {
                stats.deopts += 1;
            }
            match outcome.results {
                Ok(results) => groups.push(results),
                Err(err) => return (EvalOutcome::error(err), stats),
            }
        } else {
            metta.module_space(ModId::TOP).borrow_mut().add(atom);
        }
    }

    (EvalOutcome::from_results(groups), stats)
}

/// Build the tiered reducer; under the `reducer` feature, `TM-C` gets a compiled
/// program built from the script's `(= lhs rhs)` equations.
#[cfg(feature = "reducer")]
fn build_tiered<'a>(metta: &'a Metta, compile_enabled: bool, atoms: &[Atom]) -> TieredReducer<'a> {
    if !compile_enabled {
        return TieredReducer::new(metta);
    }
    let equations = collect_equations(atoms);
    // Soundness: the compiled reducer only knows the user's equations. If a
    // function head is *also* defined by the imported stdlib, the reference would
    // reduce via the extra rules too (different result multiset), so do not
    // compile - deopt to the reference instead. The user defs are not added to
    // the module space until after this call, so a non-empty query here means
    // stdlib already defines that head.
    // A program with no equations can still reduce grounded bangs in-MORK via
    // the host-call bridge (e.g. `!(+ 1 2)`, `!(add-atom &self X)`), so compile
    // even when `equations` is empty. Only a stdlib head collision deopts.
    if stdlib_defines_any_head(metta, &equations) {
        return TieredReducer::new(metta);
    }
    TieredReducer::with_compiled(metta, &equations)
}

/// Whether the (stdlib-only) module space already has a `(= lhs $X)` rule for any
/// of the user's equation LHSs.
#[cfg(feature = "reducer")]
fn stdlib_defines_any_head(metta: &Metta, equations: &[(Atom, Atom)]) -> bool {
    let space = metta.module_space(ModId::TOP);
    let eq = Atom::sym("=");
    equations.iter().any(|(lhs, _)| {
        let x = Atom::Variable(VariableAtom::new("__reduceX").make_unique());
        let query = Atom::expr([eq.clone(), lhs.clone(), x]);
        !space.borrow().query(&query).is_empty()
    })
}

#[cfg(not(feature = "reducer"))]
fn build_tiered<'a>(metta: &'a Metta, _compile_enabled: bool, _atoms: &[Atom]) -> TieredReducer<'a> {
    TieredReducer::new(metta)
}

/// Collect top-level `(= lhs rhs)` equations (skipping bang targets).
#[cfg(feature = "reducer")]
fn collect_equations(atoms: &[Atom]) -> Vec<(Atom, Atom)> {
    let eq = Atom::sym("=");
    let bang = Atom::sym("!");
    let mut out = Vec::new();
    let mut skip_next = false;
    for atom in atoms {
        if *atom == bang {
            skip_next = true;
            continue;
        }
        if skip_next {
            skip_next = false;
            continue;
        }
        if let Atom::Expression(e) = atom {
            let cs = e.children();
            if cs.len() == 3 && cs[0] == eq {
                out.push((cs[1].clone(), cs[2].clone()));
            }
        }
    }
    out
}

/// Parse `source`, load its non-bang definitions into the module space, and
/// return `(equations, bang_targets)` -- the setup a reducer benchmark needs to
/// then time reduction in isolation (Phase 10.5). Definitions are added once so
/// both the reference interpreter and the compiled program see them.
#[cfg(feature = "reducer")]
pub fn load_for_bench(metta: &Metta, source: &str) -> (Vec<(Atom, Atom)>, Vec<Atom>) {
    let mut atoms: Vec<Atom> = Vec::new();
    {
        let tokenizer = metta.tokenizer().borrow();
        let mut parser = SExprParser::new(source);
        while let Ok(Some(atom)) = parser.parse(&tokenizer) {
            atoms.push(atom);
        }
    }
    let bang = Atom::sym("!");
    let mut bangs = Vec::new();
    let mut interpret_next = false;
    for atom in &atoms {
        if *atom == bang {
            interpret_next = true;
        } else if interpret_next {
            interpret_next = false;
            bangs.push(atom.clone());
        } else {
            metta.module_space(ModId::TOP).borrow_mut().add(atom.clone());
        }
    }
    (collect_equations(&atoms), bangs)
}
