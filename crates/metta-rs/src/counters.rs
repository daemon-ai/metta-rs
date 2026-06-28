//! Lightweight thread-local work counters, so callers can observe how much work
//! a query actually did (e.g. how many candidates the prefilter visited). These
//! are diagnostics only and do not affect results.
//!
//! Phase 11 adds an opt-in, near-zero-cost **phase profiler**: a scoped
//! [`enter`] guard accumulates inclusive wall time per [`Phase`] (Parse, Load,
//! Reduce, Query, Codec, ...), so a profiling run can attribute the pipeline's
//! cost. Timing is only taken when [`set_profiling(true)`](set_profiling) is
//! set; otherwise the guard is a single flag check. Phases are placed at
//! non-self-nesting boundaries (e.g. `Query` at `Space::query`, `Codec` at
//! encode/decode), so they nest cleanly (`Reduce` ⊇ `Query` ⊇ `Codec`) and the
//! report attributes self-time by subtraction.

use std::cell::Cell;
use std::time::Instant;

thread_local! {
    static QUERIES: Cell<u64> = const { Cell::new(0) };
    static CANDIDATES: Cell<u64> = const { Cell::new(0) };
    static NATIVE_MATCHED: Cell<u64> = const { Cell::new(0) };
    static NATIVE_FALLBACK: Cell<u64> = const { Cell::new(0) };
    static JOINS: Cell<u64> = const { Cell::new(0) };
    static JOIN_MAX_INTERMEDIATE: Cell<u64> = const { Cell::new(0) };
    // Dynamic-class candidates that did vs did not produce a match in
    // `single_query`. The *unmatched* count is the precise "wasted scan" signal:
    // candidates a deeper index could have pruned (vs a large legitimate answer
    // set, where most visited candidates match and indexing cannot help). Spike
    // diagnostic for P4 (Engine B deeper indexing).
    static CAND_MATCHED: Cell<u64> = const { Cell::new(0) };
    static CAND_UNMATCHED: Cell<u64> = const { Cell::new(0) };

    // --- phase profiler (Phase 11) ---
    static PROFILING: Cell<bool> = const { Cell::new(false) };
    static PHASE_NANOS: Cell<[u64; N_PHASES]> = const { Cell::new([0; N_PHASES]) };
    // Extra work counters (only meaningful under profiling, but cheap always).
    static ATOMS_INSERTED: Cell<u64> = const { Cell::new(0) };
    static MATCH_ATOMS_CALLS: Cell<u64> = const { Cell::new(0) };
    static INTERNS: Cell<u64> = const { Cell::new(0) };

    // --- relational auto-router (Engine C) ---
    // Forward-chaining `(rule-engine ...)` bangs answered by the in-MORK
    // set-at-a-time derivation engine (the materialization is committed, then the
    // bang's result is confirmed by the reference over the saturated space).
    static RELATIONAL_DERIVES: Cell<u64> = const { Cell::new(0) };
    /// Times the relational auto-router answered a `(rule-engine ...)` re-run
    /// *incrementally* (reusing the prior closure + only the added facts' delta)
    /// rather than recomputing from scratch.
    static RELATIONAL_INCREMENTAL: Cell<u64> = const { Cell::new(0) };
    /// Times the relational auto-router answered a recursive *in-loop truth
    /// revision* query (the revised-belief fixpoint computed by
    /// [`crate::derive::forward_chain_revised`]).
    static RELATIONAL_REVISED: Cell<u64> = const { Cell::new(0) };
    /// Times the auto-router answered a recursive relational query by *tabling*
    /// ([`crate::derive::tabled_query`]) -- memoized backward chaining.
    static RELATIONAL_TABLED: Cell<u64> = const { Cell::new(0) };
    /// Times the auto-router answered a goal-directed *backward proof-search*
    /// bang via Engine BC ([`crate::resolve::backward_resolve`]).
    static RELATIONAL_RESOLVED: Cell<u64> = const { Cell::new(0) };
    /// Times a recognized recursive predicate was answered by *general predicate
    /// tabling* (memoizing grounded op delegating clause bodies to the interpreter).
    static PREDICATE_TABLED: Cell<u64> = const { Cell::new(0) };
    /// Times a bang was answered from the cross-bang reduction memo (a cached
    /// result reused because it was space-independent or the space epoch was
    /// unchanged) -- the invalidation-aware runtime (§14.13).
    static MEMO_HITS: Cell<u64> = const { Cell::new(0) };
}

/// Pipeline phases attributed by the profiler.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Phase {
    /// Parsing / tokenizing source text.
    Parse,
    /// Inserting atoms into the space (definition load + commits).
    Load,
    /// Reducing one bang (the whole reduction, inclusive of Query/Codec).
    Reduce,
    /// A `Space::query` call (inclusive of Codec done inside it).
    Query,
    /// Codec encode/decode.
    Codec,
}

const N_PHASES: usize = 5;

const fn phase_idx(p: Phase) -> usize {
    match p {
        Phase::Parse => 0,
        Phase::Load => 1,
        Phase::Reduce => 2,
        Phase::Query => 3,
        Phase::Codec => 4,
    }
}

/// Inclusive wall-nanoseconds accumulated per phase.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub struct PhaseTimings {
    pub parse_ns: u64,
    pub load_ns: u64,
    pub reduce_ns: u64,
    pub query_ns: u64,
    pub codec_ns: u64,
    pub atoms_inserted: u64,
    pub match_atoms_calls: u64,
    pub interns: u64,
}

/// Enable/disable the phase profiler for this thread (off by default).
pub fn set_profiling(on: bool) {
    PROFILING.with(|c| c.set(on));
}

/// Reset all phase timers and extra counters.
pub fn reset_phases() {
    PHASE_NANOS.with(|c| c.set([0; N_PHASES]));
    ATOMS_INSERTED.with(|c| c.set(0));
    MATCH_ATOMS_CALLS.with(|c| c.set(0));
    INTERNS.with(|c| c.set(0));
}

/// Read the accumulated phase timings.
pub fn phase_timings() -> PhaseTimings {
    let p = PHASE_NANOS.with(|c| c.get());
    PhaseTimings {
        parse_ns: p[phase_idx(Phase::Parse)],
        load_ns: p[phase_idx(Phase::Load)],
        reduce_ns: p[phase_idx(Phase::Reduce)],
        query_ns: p[phase_idx(Phase::Query)],
        codec_ns: p[phase_idx(Phase::Codec)],
        atoms_inserted: ATOMS_INSERTED.with(|c| c.get()),
        match_atoms_calls: MATCH_ATOMS_CALLS.with(|c| c.get()),
        interns: INTERNS.with(|c| c.get()),
    }
}

/// A scoped phase timer; on drop it adds the elapsed wall time to `phase`.
/// Near-zero-cost when profiling is off (one flag load, no `Instant`).
#[must_use]
pub struct PhaseGuard {
    phase: Phase,
    start: Option<Instant>,
}

/// Begin timing `phase` for the lifetime of the returned guard.
pub fn enter(phase: Phase) -> PhaseGuard {
    let start = if PROFILING.with(|c| c.get()) {
        Some(Instant::now())
    } else {
        None
    };
    PhaseGuard { phase, start }
}

impl Drop for PhaseGuard {
    fn drop(&mut self) {
        if let Some(start) = self.start {
            let elapsed = start.elapsed().as_nanos() as u64;
            let i = phase_idx(self.phase);
            PHASE_NANOS.with(|c| {
                let mut arr = c.get();
                arr[i] = arr[i].saturating_add(elapsed);
                c.set(arr);
            });
        }
    }
}

/// Record `n` atoms inserted into the store.
pub fn record_inserts(n: u64) {
    ATOMS_INSERTED.with(|c| c.set(c.get().saturating_add(n)));
}

/// Record one `match_atoms` invocation.
pub fn record_match_atoms() {
    MATCH_ATOMS_CALLS.with(|c| c.set(c.get().saturating_add(1)));
}

/// Record one grounded-registry intern.
pub fn record_intern() {
    INTERNS.with(|c| c.set(c.get().saturating_add(1)));
}

/// Record one `(rule-engine ...)` materialization answered by the relational
/// derivation engine (Engine C).
pub fn record_relational_derive() {
    RELATIONAL_DERIVES.with(|c| c.set(c.get().saturating_add(1)));
}

/// Record one incremental relational re-derivation (delta-only maintenance).
pub fn record_relational_incremental() {
    RELATIONAL_INCREMENTAL.with(|c| c.set(c.get().saturating_add(1)));
}

/// Record one in-loop truth-revision query answered by the revising engine.
pub fn record_relational_revised() {
    RELATIONAL_REVISED.with(|c| c.set(c.get().saturating_add(1)));
}

/// Record one recursive relational query answered by the tabling engine.
pub fn record_relational_tabled() {
    RELATIONAL_TABLED.with(|c| c.set(c.get().saturating_add(1)));
}

/// Record one backward proof-search bang answered by Engine BC.
pub fn record_relational_resolved() {
    RELATIONAL_RESOLVED.with(|c| c.set(c.get().saturating_add(1)));
}

/// Record one predicate call answered by general predicate tabling.
pub fn record_predicate_tabled() {
    PREDICATE_TABLED.with(|c| c.set(c.get().saturating_add(1)));
}

/// Record one bang answered from the cross-bang reduction memo.
pub fn record_memo_hit() {
    MEMO_HITS.with(|c| c.set(c.get().saturating_add(1)));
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
    /// Dynamic candidates that produced at least one match (legitimate answer).
    pub cand_matched: u64,
    /// Dynamic candidates that produced no match (prunable "wasted scan").
    pub cand_unmatched: u64,
    /// Number of native conjunctive joins executed (planner path taken).
    pub joins: u64,
    /// Largest intermediate accumulator size seen across those joins (the proof
    /// that selectivity ordering keeps intermediates small).
    pub join_max_intermediate: u64,
    /// `(rule-engine ...)` materializations answered by the relational engine.
    pub relational_derives: u64,
    pub relational_incremental: u64,
    pub relational_revised: u64,
    pub relational_tabled: u64,
    pub relational_resolved: u64,
    pub predicate_tabled: u64,
    pub memo_hits: u64,
}

/// Reset the thread-local counters to zero (including phase timers).
pub fn reset() {
    QUERIES.with(|c| c.set(0));
    CANDIDATES.with(|c| c.set(0));
    NATIVE_MATCHED.with(|c| c.set(0));
    NATIVE_FALLBACK.with(|c| c.set(0));
    JOINS.with(|c| c.set(0));
    JOIN_MAX_INTERMEDIATE.with(|c| c.set(0));
    CAND_MATCHED.with(|c| c.set(0));
    CAND_UNMATCHED.with(|c| c.set(0));
    RELATIONAL_DERIVES.with(|c| c.set(0));
    RELATIONAL_INCREMENTAL.with(|c| c.set(0));
    RELATIONAL_REVISED.with(|c| c.set(0));
    RELATIONAL_TABLED.with(|c| c.set(0));
    RELATIONAL_RESOLVED.with(|c| c.set(0));
    PREDICATE_TABLED.with(|c| c.set(0));
    MEMO_HITS.with(|c| c.set(0));
    reset_phases();
}

/// Read the current thread-local counters.
pub fn snapshot() -> QueryCounters {
    QueryCounters {
        queries: QUERIES.with(|c| c.get()),
        candidates_visited: CANDIDATES.with(|c| c.get()),
        native_matched: NATIVE_MATCHED.with(|c| c.get()),
        native_fallback: NATIVE_FALLBACK.with(|c| c.get()),
        cand_matched: CAND_MATCHED.with(|c| c.get()),
        cand_unmatched: CAND_UNMATCHED.with(|c| c.get()),
        joins: JOINS.with(|c| c.get()),
        join_max_intermediate: JOIN_MAX_INTERMEDIATE.with(|c| c.get()),
        relational_derives: RELATIONAL_DERIVES.with(|c| c.get()),
        relational_incremental: RELATIONAL_INCREMENTAL.with(|c| c.get()),
        relational_revised: RELATIONAL_REVISED.with(|c| c.get()),
        relational_tabled: RELATIONAL_TABLED.with(|c| c.get()),
        relational_resolved: RELATIONAL_RESOLVED.with(|c| c.get()),
        predicate_tabled: PREDICATE_TABLED.with(|c| c.get()),
        memo_hits: MEMO_HITS.with(|c| c.get()),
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

/// Record the disposition of one dynamic candidate: whether `match_atoms`
/// produced at least one binding. Spike diagnostic (P4): the unmatched count is
/// the prunable "wasted scan", distinct from a large legitimate answer set.
pub(crate) fn record_candidate_match(matched: bool) {
    if matched {
        CAND_MATCHED.with(|c| c.set(c.get().saturating_add(1)));
    } else {
        CAND_UNMATCHED.with(|c| c.set(c.get().saturating_add(1)));
    }
}

/// Record one native conjunctive join with its peak intermediate size.
pub(crate) fn record_join(max_intermediate: usize) {
    JOINS.with(|c| c.set(c.get().saturating_add(1)));
    JOIN_MAX_INTERMEDIATE.with(|c| {
        c.set(c.get().max(max_intermediate as u64));
    });
}
