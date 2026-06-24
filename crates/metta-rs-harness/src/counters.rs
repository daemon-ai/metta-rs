//! Internal work counters.
//!
//! Placeholder for the richer counter set in the design (trie nodes visited,
//! unification attempts, bindings created, ...). Wired here so the record schema
//! is stable; populated as the backends gain instrumentation.

use serde::{Deserialize, Serialize};

#[derive(Debug, Default, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Counters {
    pub decoded_atoms: u64,
    pub result_branches: u64,
    pub host_calls: u64,
    pub deopts: u64,
}
