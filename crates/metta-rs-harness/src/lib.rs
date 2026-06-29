//! Differential + benchmark harness for the metta-rs backends.
//!
//! One runner, one oracle, one record, every backend. Correctness is judged on
//! normalized [`EvalOutcome`]s compared by [`oracle::compare`]; benchmarks reuse
//! the same path so a benchmark is also a correctness check. Targets we have not
//! met yet are expressed as runnable-but-red entries classified against an
//! `expected_fail` set by [`report`].

// The tiered evaluator + accelerated grounded ops now live in `metta-rs-runner`
// (the consumable crate); re-exported here so `crate::reducer_drive::*` /
// `crate::accel_tabling::*` and `metta_rs_harness::reducer_drive::*` keep resolving.
pub use metta_rs_runner::reducer_drive;
#[cfg(feature = "reducer")]
pub use metta_rs_runner::accel_tabling;
pub mod backend;
pub mod counters;
pub mod corpus;
pub mod meter;
pub mod oracle;
pub mod outcome;
pub mod realworld;
pub mod report;
pub mod runner;
pub mod spacebench;
pub mod taxonomy;
pub mod workload;

/// Counting global allocator, so the harness can measure bytes-per-atom for each
/// backend. Opt-in via the `count-alloc` feature: a `#[global_allocator]` must be
/// unique per binary, and PathMap's `jemalloc` (pulled by `reducer`) is itself a
/// global allocator -- so a default-on counter would conflict the moment any
/// workspace member enables `reducer` (feature unification). The memory
/// benchmarks run with `--features count-alloc` (without `reducer`/`dhat`).
#[cfg(all(feature = "count-alloc", not(feature = "reducer"), not(feature = "dhat")))]
#[global_allocator]
static GLOBAL: meter::CountingAlloc = meter::CountingAlloc;

/// dhat heap profiler as the global allocator (Phase 11 allocation profiling).
/// Only when `dhat` is enabled and `reducer` is not (reducer pulls jemalloc's
/// own global allocator). A `dhat::Profiler` must be created in `main`.
#[cfg(all(feature = "dhat", not(feature = "reducer")))]
#[global_allocator]
static DHAT_ALLOC: dhat::Alloc = dhat::Alloc;

pub use backend::Backend;
pub use oracle::{compare, Divergence};
pub use outcome::{EvalOutcome, Metrics, RunRecord};
pub use runner::{run, Scenario, SourceScenario};
