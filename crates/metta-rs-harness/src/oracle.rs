//! The differential oracle: compare two run records structurally.

use serde::{Deserialize, Serialize};

use crate::outcome::RunRecord;

/// A single way two runs disagreed. An empty `Vec<Divergence>` means parity.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum Divergence {
    /// Result multisets differ (atoms only in a / only in b).
    ResultMultiset {
        only_in_a: Vec<String>,
        only_in_b: Vec<String>,
    },
    /// Error presence/category differs.
    ErrorClass {
        a: Option<String>,
        b: Option<String>,
    },
}

/// Compare two records. Returns the list of divergences (empty == parity).
pub fn compare(a: &RunRecord, b: &RunRecord) -> Vec<Divergence> {
    let mut divergences = Vec::new();

    // Error category (presence), not the exact message.
    if a.outcome.error.is_some() != b.outcome.error.is_some() {
        divergences.push(Divergence::ErrorClass {
            a: a.outcome.error.clone(),
            b: b.outcome.error.clone(),
        });
    }

    // Result multiset with multiplicity preserved.
    let only_in_a = multiset_difference(&a.outcome.results, &b.outcome.results);
    let only_in_b = multiset_difference(&b.outcome.results, &a.outcome.results);
    if !only_in_a.is_empty() || !only_in_b.is_empty() {
        divergences.push(Divergence::ResultMultiset {
            only_in_a,
            only_in_b,
        });
    }

    divergences
}

/// Elements of `a` not covered by `b`, preserving multiplicity. Both inputs are
/// sorted, so a merge walk computes the multiset difference.
fn multiset_difference(a: &[String], b: &[String]) -> Vec<String> {
    let mut out = Vec::new();
    let (mut i, mut j) = (0usize, 0usize);
    while i < a.len() {
        if j >= b.len() {
            out.push(a[i].clone());
            i += 1;
        } else if a[i] == b[j] {
            i += 1;
            j += 1;
        } else if a[i] < b[j] {
            out.push(a[i].clone());
            i += 1;
        } else {
            j += 1;
        }
    }
    out
}
