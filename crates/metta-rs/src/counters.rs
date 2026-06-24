//! Lightweight thread-local work counters, so callers can observe how much work
//! a query actually did (e.g. how many candidates the prefilter visited). These
//! are diagnostics only and do not affect results.

use std::cell::Cell;

thread_local! {
    static QUERIES: Cell<u64> = const { Cell::new(0) };
    static CANDIDATES: Cell<u64> = const { Cell::new(0) };
}

/// A snapshot of the thread-local counters.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub struct QueryCounters {
    /// Number of `single_query` calls.
    pub queries: u64,
    /// Total candidate atoms visited (decoded + confirmed) across those queries.
    pub candidates_visited: u64,
}

/// Reset the thread-local counters to zero.
pub fn reset() {
    QUERIES.with(|c| c.set(0));
    CANDIDATES.with(|c| c.set(0));
}

/// Read the current thread-local counters.
pub fn snapshot() -> QueryCounters {
    QueryCounters {
        queries: QUERIES.with(|c| c.get()),
        candidates_visited: CANDIDATES.with(|c| c.get()),
    }
}

/// Record one query that visited `candidates` candidate atoms.
pub(crate) fn record_query(candidates: u64) {
    QUERIES.with(|c| c.set(c.get().saturating_add(1)));
    CANDIDATES.with(|c| c.set(c.get().saturating_add(candidates)));
}
