//! Reducer driving for the tiered backends (`TM-F`/`TM-C`), Phase 10.1.
//!
//! These are the runner-coupled reducer implementations: they need the
//! `hyperon` runner (for single-expression evaluation), so they live in the
//! harness rather than in `metta-rs` (which holds only the reducer traits).
//!
//! - [`ReferenceReducer`] is the oracle: it evaluates one expression exactly as
//!   `Metta::run` would for a `!`-bang, via `Metta::evaluate_atom`.
//! - [`TieredReducer`] composes the compiled path ([`metta_rs::reducer::MorkReducer`],
//!   which always deopts in 10.1) with the reference path and owns the deopt
//!   handoff, recording whether a deopt occurred.

use hyperon::metta::runner::Metta;
use hyperon_atom::Atom;
use metta_rs::reducer::{
    Budget, DeoptReason, EvalStep, EvaluationContext, MeTTaReducer, MorkReducer,
};

/// The canonical reference path: evaluate one expression via the Hyperon
/// interpreter, reproducing `Metta::run`'s per-bang semantics.
pub struct ReferenceReducer<'a> {
    metta: &'a Metta,
}

impl<'a> ReferenceReducer<'a> {
    pub fn new(metta: &'a Metta) -> Self {
        Self { metta }
    }

    /// Evaluate one bang expression to its result multiset (or an error string,
    /// matching `Metta::run`'s contract).
    pub fn evaluate(&self, expr: Atom) -> Result<Vec<Atom>, String> {
        self.metta.evaluate_atom(expr)
    }
}

/// Outcome of evaluating one bang expression through the tiered reducer.
pub struct BangOutcome {
    /// The bang's result multiset, or an error (mirrors `evaluate_atom`).
    pub results: Result<Vec<Atom>, String>,
    /// Whether the compiled path deopted to the reference interpreter.
    pub deopted: bool,
}

/// The tiered reducer: consult the compiled MORK path, and (until compilation
/// lands in 10.2) deopt to the reference interpreter. Owns the deopt handoff.
pub struct TieredReducer<'a> {
    reference: ReferenceReducer<'a>,
    /// `false` for `TM-F` (forced fallback: never attempt the compiled path);
    /// `true` for `TM-C` (attempt the compiled path first). In 10.1 both deopt.
    compile_enabled: bool,
}

impl<'a> TieredReducer<'a> {
    pub fn new(metta: &'a Metta, compile_enabled: bool) -> Self {
        Self {
            reference: ReferenceReducer::new(metta),
            compile_enabled,
        }
    }

    /// Evaluate one bang expression: consult the compiled path, then deopt to
    /// the reference interpreter, reporting whether a deopt happened.
    pub fn evaluate(&self, expr: Atom) -> BangOutcome {
        let deopted = self.consult_compiled(&expr);
        let results = self.reference.evaluate(expr);
        BangOutcome { results, deopted }
    }

    /// Drive the compiled [`MorkReducer`] one step. Returns `true` if it deopted
    /// (the only outcome in 10.1) and the reference path must run. `TM-F` skips
    /// the attempt entirely (forced fallback).
    fn consult_compiled(&self, expr: &Atom) -> bool {
        if !self.compile_enabled {
            return true;
        }
        let mork = MorkReducer::new();
        let mut cursor = match mork.begin(expr.clone(), EvaluationContext::default()) {
            Ok(cursor) => cursor,
            Err(_) => return true,
        };
        let mut budget = Budget::unbounded();
        match cursor.step(&mut budget) {
            // 10.1: the compiled path always deopts.
            Ok(EvalStep::Deopt(DeoptReason::NotCompiledYet)) => true,
            Ok(EvalStep::Deopt(_)) => true,
            // Any non-deopt outcome (a future compiled result) means no deopt;
            // 10.1 never reaches this, but be explicit.
            _ => false,
        }
    }
}
