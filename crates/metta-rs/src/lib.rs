//! Rust integration layer for running MeTTa over MORK.
//!
//! `metta-rs` implements a Hyperon `Space`/`SpaceMut` backend ([`MorkSpace`])
//! whose storage is a MORK `PathMap` trie. Matching reuses Hyperon's own
//! matcher, so the supported (symbolic + primitive-grounded) subset is
//! bit-for-bit compatible with `GroundingSpace`. The MORK-native reducer
//! (Deliverable B) is scaffolded in [`reducer`] and currently deoptimizes.

pub mod bindings;
pub mod codec;
pub mod counters;
pub mod error;
/// Native fine-grained equational evaluator (T4): linear-time structural
/// reduction over an Rc-shared term representation, deopting outside the
/// supported deterministic symbolic subset. Needs no MORK kernel.
pub mod eval;
pub mod grounded;
pub mod join;
pub mod namespace;
pub mod native;
pub mod query;
pub mod reducer;
pub mod space;
pub mod store;

pub use codec::EncodedExpr;
pub use error::{MorkError, Result};
pub use grounded::GroundedRegistry;
pub use space::MorkSpace;
pub use store::MorkStore;

/// The vendored MORK kernel, available when the `reducer` feature is enabled.
/// Deliverable B (the MORK-native reducer) compiles MeTTa reduction onto its
/// rewrite engine (`Space::metta_calculus` / `transform_multi_multi_io`).
#[cfg(feature = "reducer")]
pub use ::mork as kernel;

/// Safe, bounded, panic-safe adapter over the MORK kernel rewrite engine
/// (Phase 10.2a). The reduction compiler (10.2b) drives reduction through this.
#[cfg(feature = "reducer")]
pub mod kernel_adapter;

/// Compile pure equality programs to self-driving MORK exec-records and reduce
/// in the kernel (Phase 10.2b, top-level subset).
#[cfg(feature = "reducer")]
pub mod compile;

/// In-MORK bulk relational derivation (set-at-a-time forward-chaining), e.g.
/// transitive closure -- the regime where in-MORK execution beats the reference
/// (T5).
#[cfg(feature = "reducer")]
pub mod derive;

/// Version of the adapter API.
pub const ADAPTER_API_VERSION: &str = env!("CARGO_PKG_VERSION");

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exposes_adapter_version() {
        assert_eq!(ADAPTER_API_VERSION, "0.1.0");
    }
}
