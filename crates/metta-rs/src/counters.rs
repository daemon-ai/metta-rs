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

    // --- phase profiler (Phase 11) ---
    static PROFILING: Cell<bool> = const { Cell::new(false) };
    static PHASE_NANOS: Cell<[u64; N_PHASES]> = const { Cell::new([0; N_PHASES]) };
    // Extra work counters (only meaningful under profiling, but cheap always).
    static ATOMS_INSERTED: Cell<u64> = const { Cell::new(0) };
    static MATCH_ATOMS_CALLS: Cell<u64> = const { Cell::new(0) };
    static INTERNS: Cell<u64> = const { Cell::new(0) };

    // --- tier-policy gate (T0) ---
    // In-MORK reduction attempts skipped by the static cost gate, and attempts
    // aborted by the wall-clock deadline backstop. Both prove the reducer never
    // pays the fine-grained pump tax.
    static GATE_PREEMPTS: Cell<u64> = const { Cell::new(0) };
    static DEADLINE_DEOPTS: Cell<u64> = const { Cell::new(0) };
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
    /// Grounded-op execution (host calls).
    GroundedExec,
    /// Committing deferred space effects.
    Commit,
    /// In-MORK reducer kernel pump (`metta_calculus` rounds).
    Pump,
}

const N_PHASES: usize = 8;

const fn phase_idx(p: Phase) -> usize {
    match p {
        Phase::Parse => 0,
        Phase::Load => 1,
        Phase::Reduce => 2,
        Phase::Query => 3,
        Phase::Codec => 4,
        Phase::GroundedExec => 5,
        Phase::Commit => 6,
        Phase::Pump => 7,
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
    pub grounded_exec_ns: u64,
    pub commit_ns: u64,
    pub pump_ns: u64,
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
        grounded_exec_ns: p[phase_idx(Phase::GroundedExec)],
        commit_ns: p[phase_idx(Phase::Commit)],
        pump_ns: p[phase_idx(Phase::Pump)],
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

/// Record one in-MORK reduction attempt skipped by the static cost gate.
pub fn record_gate_preempt() {
    GATE_PREEMPTS.with(|c| c.set(c.get().saturating_add(1)));
}

/// Record one in-MORK reduction aborted by the wall-clock deadline backstop.
pub fn record_deadline_deopt() {
    DEADLINE_DEOPTS.with(|c| c.set(c.get().saturating_add(1)));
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
    /// In-MORK reduction attempts skipped by the static cost gate (T0).
    pub gate_preempts: u64,
    /// In-MORK reductions aborted by the wall-clock deadline backstop (T0).
    pub deadline_deopts: u64,
}

/// Reset the thread-local counters to zero (including phase timers).
pub fn reset() {
    QUERIES.with(|c| c.set(0));
    CANDIDATES.with(|c| c.set(0));
    NATIVE_MATCHED.with(|c| c.set(0));
    NATIVE_FALLBACK.with(|c| c.set(0));
    JOINS.with(|c| c.set(0));
    JOIN_MAX_INTERMEDIATE.with(|c| c.set(0));
    GATE_PREEMPTS.with(|c| c.set(0));
    DEADLINE_DEOPTS.with(|c| c.set(0));
    reset_phases();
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
        gate_preempts: GATE_PREEMPTS.with(|c| c.get()),
        deadline_deopts: DEADLINE_DEOPTS.with(|c| c.get()),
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
