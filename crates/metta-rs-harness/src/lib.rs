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
pub mod oracle;
pub mod outcome;
pub mod report;
pub mod runner;
pub mod spacebench;
pub mod workload;

pub use backend::Backend;
pub use oracle::{compare, Divergence};
pub use outcome::{EvalOutcome, Metrics, RunRecord};
pub use runner::{run, Scenario, SourceScenario};
