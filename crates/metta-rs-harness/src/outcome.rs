//! Normalized evaluation outcome and the run record emitted by the harness.

use std::collections::HashMap;

use hyperon_atom::Atom;
use serde::{Deserialize, Serialize};

use crate::backend::Backend;

/// Canonicalize an atom to a string with variables renamed in first-occurrence
/// order (`$0`, `$1`, ...), so alpha-equivalent atoms compare equal.
pub fn canonical_atom(atom: &Atom) -> String {
    let mut map: HashMap<String, usize> = HashMap::new();
    let mut next = 0usize;
    canonical_inner(atom, &mut map, &mut next)
}

fn canonical_inner(atom: &Atom, map: &mut HashMap<String, usize>, next: &mut usize) -> String {
    match atom {
        Atom::Symbol(s) => s.name().to_string(),
        Atom::Variable(v) => {
            let idx = *map.entry(v.name()).or_insert_with(|| {
                let i = *next;
                *next += 1;
                i
            });
            format!("${idx}")
        }
        Atom::Grounded(_) => atom.to_string(),
        Atom::Expression(e) => {
            let parts: Vec<String> = e
                .children()
                .iter()
                .map(|c| canonical_inner(c, map, next))
                .collect();
            format!("({})", parts.join(" "))
        }
    }
}

/// Normalized result of running a scenario under a backend.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct EvalOutcome {
    /// Canonicalized result atoms as a sorted multiset (multiplicity preserved).
    pub results: Vec<String>,
    /// Error category/message if the run failed, else `None`.
    pub error: Option<String>,
    /// Canonicalized sorted multiset of the top-module space's atoms after the
    /// run (defs + committed effects), for effect/exactly-once parity (10.4).
    #[serde(default)]
    pub space_atoms: Vec<String>,
}

impl EvalOutcome {
    pub fn from_results(results: Vec<Vec<Atom>>) -> Self {
        let mut flat: Vec<String> = results
            .iter()
            .flat_map(|group| group.iter().map(canonical_atom))
            .collect();
        flat.sort();
        Self {
            results: flat,
            error: None,
            space_atoms: Vec::new(),
        }
    }

    pub fn error(message: impl Into<String>) -> Self {
        Self {
            results: Vec::new(),
            error: Some(message.into()),
            space_atoms: Vec::new(),
        }
    }

    pub fn result_count(&self) -> usize {
        self.results.len()
    }
}

/// Coarse metrics recorded for every run.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Metrics {
    pub wall_us: u64,
    pub result_count: usize,
    /// Number of MorkSpace `single_query` calls during the run (0 for RG).
    pub queries: u64,
    /// Total candidate atoms the prefilter visited across those queries.
    pub candidates_visited: u64,
    /// Dynamic candidates that produced no match (prunable "wasted scan"). Spike
    /// diagnostic (P4): high vs `candidates_visited` => scan-bound/prunable; low
    /// => answer-set-bound (a large legitimate result the index cannot prune).
    #[serde(default)]
    pub cand_unmatched: u64,
    /// Bang expressions evaluated via the tiered reducer (0 for non-TM backends).
    pub reducer_steps: u64,
    /// Of those, how many deopted to the reference interpreter (0 for non-TM).
    pub deopts: u64,
    /// `(rule-engine ...)` bangs answered by the in-MORK relational engine (C).
    #[serde(default)]
    pub relational_derives: u64,
    #[serde(default)]
    pub relational_incremental: u64,
    /// In-loop truth-revision queries answered by the revising engine (C).
    #[serde(default)]
    pub relational_revised: u64,
    /// Recursive relational queries answered by the tabling engine (C).
    #[serde(default)]
    pub relational_tabled: u64,
    /// Backward proof-search bangs answered by Engine BC.
    #[serde(default)]
    pub relational_resolved: u64,
    /// Predicate calls answered by general predicate tabling.
    #[serde(default)]
    pub predicate_tabled: u64,
    /// Bangs answered from the cross-bang reduction memo (invalidation-aware runtime).
    #[serde(default)]
    pub memo_hits: u64,
    /// Per-phase wall nanoseconds (Phase 11 profiler; all 0 unless profiling on).
    /// Phases nest: `reduce_ns` >= `query_ns` >= `codec_ns` done inside it.
    #[serde(default)]
    pub phases: PhaseMetrics,
}

/// Inclusive per-phase wall time and work counts captured by the profiler.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct PhaseMetrics {
    pub parse_ns: u64,
    pub load_ns: u64,
    pub reduce_ns: u64,
    pub query_ns: u64,
    pub codec_ns: u64,
    pub atoms_inserted: u64,
    pub match_atoms_calls: u64,
    pub interns: u64,
}

/// One machine-readable record per (backend, scenario) run.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RunRecord {
    pub backend: Backend,
    pub scenario_id: String,
    pub seed: u64,
    pub outcome: EvalOutcome,
    pub metrics: Metrics,
}
