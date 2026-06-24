//! The single runner: execute a scenario under a backend, produce a record.

use std::panic::{self, AssertUnwindSafe};
use std::time::Instant;

use hyperon::metta::runner::modules::ModId;
use hyperon::metta::runner::Metta;
use hyperon::metta::text::SExprParser;
use hyperon_atom::Atom;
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
}

/// A scenario built from a fixed MeTTa source string.
pub struct SourceScenario {
    pub id: String,
    pub seed: u64,
    pub source: String,
    pub expected_count: Option<usize>,
}

impl SourceScenario {
    pub fn new(id: impl Into<String>, source: impl Into<String>) -> Self {
        Self {
            id: id.into(),
            seed: 0,
            source: source.into(),
            expected_count: None,
        }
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
        let metta = backend.build_metta();
        if backend.uses_reducer() {
            evaluate_via_reducer(&metta, scenario.source(), backend)
        } else {
            let outcome = match metta.run(SExprParser::new(scenario.source())) {
                Ok(results) => EvalOutcome::from_results(results),
                Err(err) => EvalOutcome::error(err),
            };
            (outcome, ReducerStats::default())
        }
    }))
    .unwrap_or_else(|payload| {
        (
            EvalOutcome::error(format!("panic: {}", panic_message(payload))),
            ReducerStats::default(),
        )
    });
    let wall_us = start.elapsed().as_micros() as u64;
    let counters = metta_rs::counters::snapshot();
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
            reducer_steps: reducer_stats.reducer_steps,
            deopts: reducer_stats.deopts,
        },
    }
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
    let compile_enabled = matches!(backend, Backend::TieredCompiled);
    let tiered = TieredReducer::new(metta, compile_enabled);

    let tokenizer = metta.tokenizer().borrow();
    let mut parser = SExprParser::new(source);
    let bang_symbol = Atom::sym("!");

    let mut groups: Vec<Vec<Atom>> = Vec::new();
    let mut stats = ReducerStats::default();
    let mut interpret_next = false;

    loop {
        match parser.parse(&tokenizer) {
            Ok(Some(atom)) => {
                if atom == bang_symbol {
                    interpret_next = true;
                } else if interpret_next {
                    interpret_next = false;
                    stats.reducer_steps += 1;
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
            Ok(None) => break,
            Err(err) => return (EvalOutcome::error(err), stats),
        }
    }

    (EvalOutcome::from_results(groups), stats)
}
