//! `metta-rs-runner`: the consumable accelerated-MeTTa evaluator.
//!
//! Wraps the core `metta-rs` engines (Engine A native evaluation, Engine C
//! relational derivation, Engine BC / general predicate tabling grounded ops)
//! behind a **tiered reducer** that deopts to the Hyperon reference interpreter
//! for anything outside the accelerated subset -- so results are never wrong.
//!
//! [`MettaRunner`] is the high-level facade: build a runner ([`MettaRunner::tiered`]
//! for the accelerated `MorkSpace` path, [`MettaRunner::reference`] for the
//! Hyperon `GroundingSpace` oracle), then [`MettaRunner::run_source`] /
//! [`MettaRunner::run_file`] to parse, load definitions, and evaluate each
//! `!`-bang. The lower-level [`TieredReducer`] and the orchestration primitives
//! ([`run_program`], [`build_metta`]) are also public for embedders that drive a
//! pre-built `Metta` themselves (e.g. the benchmark harness).
//!
//! Without the `reducer` feature the tiered path is inert: every bang deopts to
//! the reference (still correct, just unaccelerated).

pub mod facade;
pub mod reducer_drive;
#[cfg(feature = "reducer")]
pub mod accel_tabling;

pub use facade::{build_metta, run_program, MettaRunner, ProgramRun, SnapshotFormat};
pub use reducer_drive::{BangOutcome, ReferenceReducer, TieredReducer};

#[cfg(feature = "reducer")]
pub use facade::collect_equations;
