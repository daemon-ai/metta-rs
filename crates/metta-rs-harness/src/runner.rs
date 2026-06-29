//! The single runner: execute a scenario under a backend, produce a record.

use std::panic::{self, AssertUnwindSafe};
use std::path::PathBuf;
use std::time::Instant;

use hyperon::metta::runner::modules::ModId;
use hyperon::metta::runner::Metta;
use hyperon::metta::text::SExprParser;
use hyperon_atom::Atom;

use crate::backend::Backend;
use crate::outcome::{EvalOutcome, Metrics, RunRecord};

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

/// Tiered-backend evaluation: delegate to the runner crate's orchestration
/// ([`metta_rs_runner::run_program`]) and adapt its result to the harness's
/// [`EvalOutcome`] + [`ReducerStats`]. TM-C enables the compiled/native tier;
/// TM-F (and the non-`reducer` build) deopt every bang to the reference.
fn evaluate_via_reducer(
    metta: &Metta,
    source: &str,
    backend: Backend,
) -> (EvalOutcome, ReducerStats) {
    let compile_enabled = matches!(backend, Backend::TieredCompiled);
    let run = metta_rs_runner::run_program(metta, source, compile_enabled);
    let stats = ReducerStats { reducer_steps: run.reducer_steps, deopts: run.deopts };
    let outcome = match run.error {
        Some(err) => EvalOutcome::error(err),
        None => EvalOutcome::from_results(run.groups),
    };
    (outcome, stats)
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
    (metta_rs_runner::collect_equations(&atoms), bangs)
}
