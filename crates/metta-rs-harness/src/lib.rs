//! Differential + benchmark harness for the metta-rs backends.
//!
//! One runner, one oracle, one record, every backend. Correctness is judged on
//! normalized [`EvalOutcome`]s compared by [`oracle::compare`]; benchmarks reuse
//! the same path so a benchmark is also a correctness check. Targets we have not
//! met yet are expressed as runnable-but-red entries classified against an
//! `expected_fail` set by [`report`].

pub mod backend;
pub mod counters;
pub mod corpus;
pub mod meter;
pub mod oracle;
pub mod outcome;
pub mod reducer_drive;
pub mod report;
pub mod runner;
pub mod spacebench;
pub mod workload;

/// Counting global allocator, so the harness can measure bytes-per-atom for each
/// backend. Disabled under the `reducer` feature, which pulls the MORK kernel
/// (and PathMap's `jemalloc`, itself a `#[global_allocator]`); the memory
/// benchmarks that need this counter run without the `reducer` feature.
#[cfg(not(feature = "reducer"))]
#[global_allocator]
static GLOBAL: meter::CountingAlloc = meter::CountingAlloc;

pub use backend::Backend;
pub use oracle::{compare, Divergence};
pub use outcome::{EvalOutcome, Metrics, RunRecord};
pub use runner::{run, Scenario, SourceScenario};
