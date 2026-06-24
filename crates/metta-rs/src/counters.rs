//! Lightweight thread-local work counters, so callers can observe how much work
//! a query actually did (e.g. how many candidates the prefilter visited). These
//! are diagnostics only and do not affect results.

use std::cell::Cell;

thread_local! {
    static QUERIES: Cell<u64> = const { Cell::new(0) };
    static CANDIDATES: Cell<u64> = const { Cell::new(0) };
    static NATIVE_MATCHED: Cell<u64> = const { Cell::new(0) };
    static NATIVE_FALLBACK: Cell<u64> = const { Cell::new(0) };
    static JOINS: Cell<u64> = const { Cell::new(0) };
    static JOIN_MAX_INTERMEDIATE: Cell<u64> = const { Cell::new(0) };
}

/// A snapshot of the thread-local counters.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub struct QueryCounters {
    /// Number of `single_query` calls.
    pub queries: u64,
    /// Total candidate atoms visited (decoded + confirmed) across those queries.
    pub candidates_visited: u64,
    /// Indexed candidates resolved by the native byte-level matcher.
    pub native_matched: u64,
    /// Indexed candidates that fell back to decode + `match_atoms`.
    pub native_fallback: u64,
    /// Number of native conjunctive joins executed (planner path taken).
    pub joins: u64,
    /// Largest intermediate accumulator size seen across those joins (the proof
    /// that selectivity ordering keeps intermediates small).
    pub join_max_intermediate: u64,
}

/// Reset the thread-local counters to zero.
pub fn reset() {
    QUERIES.with(|c| c.set(0));
    CANDIDATES.with(|c| c.set(0));
    NATIVE_MATCHED.with(|c| c.set(0));
    NATIVE_FALLBACK.with(|c| c.set(0));
    JOINS.with(|c| c.set(0));
    JOIN_MAX_INTERMEDIATE.with(|c| c.set(0));
}

/// Read the current thread-local counters.
pub fn snapshot() -> QueryCounters {
    QueryCounters {
        queries: QUERIES.with(|c| c.get()),
        candidates_visited: CANDIDATES.with(|c| c.get()),
        native_matched: NATIVE_MATCHED.with(|c| c.get()),
        native_fallback: NATIVE_FALLBACK.with(|c| c.get()),
        joins: JOINS.with(|c| c.get()),
        join_max_intermediate: JOIN_MAX_INTERMEDIATE.with(|c| c.get()),
    }
}

/// Record one query that visited `candidates` candidate atoms.
pub(crate) fn record_query(candidates: u64) {
    QUERIES.with(|c| c.set(c.get().saturating_add(1)));
    CANDIDATES.with(|c| c.set(c.get().saturating_add(candidates)));
}

/// Record the disposition of one indexed candidate: `true` if it was resolved
/// natively (match or no-match), `false` if it fell back to `match_atoms`.
pub(crate) fn record_native(resolved_natively: bool) {
    if resolved_natively {
        NATIVE_MATCHED.with(|c| c.set(c.get().saturating_add(1)));
    } else {
        NATIVE_FALLBACK.with(|c| c.set(c.get().saturating_add(1)));
    }
}

/// Record one native conjunctive join with its peak intermediate size.
pub(crate) fn record_join(max_intermediate: usize) {
    JOINS.with(|c| c.set(c.get().saturating_add(1)));
    JOIN_MAX_INTERMEDIATE.with(|c| {
        c.set(c.get().max(max_intermediate as u64));
    });
}
