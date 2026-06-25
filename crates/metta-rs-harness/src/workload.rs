//! Deterministic workload generation for scaling benchmarks.
//!
//! `generate` is a pure function of `(atom_count, seed)` producing a MeTTa
//! program of `atom_count` equation facts plus one anchored lookup with a known
//! result cardinality, so a benchmark can assert correctness while measuring how
//! query latency scales with stored size.

use serde::{Deserialize, Serialize};

use crate::runner::SourceScenario;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct WorkloadSpec {
    pub atom_count: u64,
    pub seed: u64,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct WorkloadManifest {
    pub spec: WorkloadSpec,
    /// Known result cardinality of the generated anchored lookup.
    pub expected_count: usize,
}

/// Generate a `(source, manifest)` pair for `spec`.
pub fn generate(spec: &WorkloadSpec) -> (String, WorkloadManifest) {
    let mut source = String::new();
    for i in 0..spec.atom_count {
        // Each fact is an equation `(= (k symI) valI)`.
        source.push_str(&format!("(= (k s{i}) v{i})\n"));
    }
    // Anchored lookup of the first key; exactly one result.
    source.push_str("!(k s0)\n");

    let manifest = WorkloadManifest {
        spec: spec.clone(),
        expected_count: if spec.atom_count > 0 { 1 } else { 0 },
    };
    (source, manifest)
}

/// Build a runnable scenario for a workload size.
pub fn scenario(spec: &WorkloadSpec) -> SourceScenario {
    let (source, manifest) = generate(spec);
    SourceScenario {
        id: format!("scaling.lookup.n{}", spec.atom_count),
        seed: spec.seed,
        source,
        expected_count: Some(manifest.expected_count),
        working_dir: None,
    }
}
