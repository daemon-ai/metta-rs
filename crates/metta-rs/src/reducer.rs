//! Tiered MORK-native reducer interfaces (Deliverable B).
//!
//! This module defines the reducer *interfaces* (doc §10.3) and a `MorkReducer`
//! that always deoptimizes. Compiling MeTTa reduction onto the MORK kernel's
//! rewrite engine ([`crate::kernel`], behind the `reducer` feature) is a later
//! deliverable (roadmap 10.2+). The differential harness implements the
//! `ReferenceReducer` (the canonical Hyperon interpreter, the oracle) and a
//! `TieredReducer` around these types; until compilation lands, every reduction
//! falls back to the reference path.
//!
//! These types intentionally depend only on `hyperon-atom` (no Hyperon runner),
//! so the adapter stays light; the runner-coupled `ReferenceReducer`/
//! `TieredReducer` live in the harness crate.

use std::time::Instant;

use hyperon_atom::Atom;

use crate::error::Result;

/// One observable step of an [`EvaluationCursor`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EvalStep {
    /// A fully reduced result atom.
    Result(Atom),
    /// A grounded operation that must be executed by the host (Hyperon) and the
    /// evaluation resumed via the stored continuation. (Roadmap 10.4.)
    HostCall(HostCallRequest),
    /// A proposed mutation of the backing space, to be committed atomically.
    /// (Roadmap 10.5.)
    SpaceDelta(SpaceDelta),
    /// The compiled reducer cannot handle the current state; the tiered runtime
    /// must hand control to the reference interpreter.
    Deopt(DeoptReason),
    /// The budget was exhausted; the cursor is resumable.
    Suspended,
    /// Evaluation is complete.
    Complete,
}

/// Why the compiled path handed control back to the reference interpreter.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DeoptReason {
    /// Compilation is not implemented for this construct yet (current default).
    NotCompiledYet,
    /// A construct outside the supported lowerable subset.
    Unsupported(String),
    /// An atom exceeds MORK's compact encoding limits (§5.3).
    Oversize,
    /// A grounded operation requiring host execution (until 10.4 wires HostCall).
    GroundedExecution,
}

/// A grounded operation suspended for host (Hyperon) execution. (Placeholder;
/// populated in roadmap 10.4.)
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HostCallRequest {
    pub op: Atom,
    pub args: Vec<Atom>,
}

/// A proposed atomic mutation of the backing space. (Placeholder; populated in
/// roadmap 10.5.)
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct SpaceDelta {
    pub added: Vec<Atom>,
    pub removed: Vec<Atom>,
}

/// A single deferred space mutation produced by an effectful grounded op
/// (Phase 10.4). Accumulated during reduction and committed atomically only on
/// successful completion, so a deopt before commit yields zero effects.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SpaceOp {
    Add(Atom),
    Remove(Atom),
}

/// Outcome of a grounded (host) call requested during in-MORK reduction.
#[derive(Debug, Clone)]
pub enum HostOutcome {
    /// A pure result multiset (no side effect); inject directly.
    Pure(Vec<Atom>),
    /// An effectful op: deferred space mutations plus the op's result value(s).
    Effect { delta: Vec<SpaceOp>, result: Vec<Atom> },
    /// The op declined to reduce (`ExecError::NoReduce`/`IncorrectArgument`);
    /// the application stays as itself (NotReducible).
    NoReduce,
    /// The op cannot be handled in-MORK (effectful-and-not-deferrable, space
    /// query, runtime error, unknown); deopt the whole reduction.
    Deopt,
}

/// Policy + executor for grounded operations encountered during reduction. The
/// caller (the harness, which has the stdlib) decides which ops are safe to run
/// in-MORK (pure) or defer (space writes), and executes the approved ones; the
/// reducer ([`crate::compile`]) only invokes this at a grounded redex.
pub trait HostCall {
    fn call(&self, op: &Atom, args: &[Atom]) -> HostOutcome;
}

/// Default host policy: every grounded op deopts (the pre-10.4 behavior). Used
/// by no-feature builds and pure reductions with no grounded ops.
#[derive(Debug, Default, Clone, Copy)]
pub struct DeoptHost;

impl HostCall for DeoptHost {
    fn call(&self, _op: &Atom, _args: &[Atom]) -> HostOutcome {
        HostOutcome::Deopt
    }
}

/// Resource bound for an evaluation. Defined now; enforced as the compiled path
/// lands (10.2+). The reference path runs to completion regardless.
#[derive(Debug, Clone, Copy)]
pub struct Budget {
    /// Maximum reduction steps before [`EvalStep::Suspended`].
    pub max_steps: u64,
    /// Maximum results to produce.
    pub max_results: usize,
    /// Optional wall-clock deadline.
    pub deadline: Option<Instant>,
}

impl Default for Budget {
    fn default() -> Self {
        Self {
            max_steps: u64::MAX,
            max_results: usize::MAX,
            deadline: None,
        }
    }
}

impl Budget {
    /// An unbounded budget (run to completion).
    pub fn unbounded() -> Self {
        Self::default()
    }
}

/// Context for an evaluation (module/space flags). Minimal for now.
#[derive(Debug, Clone, Default)]
pub struct EvaluationContext {
    /// Optional interpreter stack-depth limit to mirror the runner's
    /// `max-stack-depth` pragma when set.
    pub max_stack_depth: Option<usize>,
}

/// Begins evaluating an expression, producing a steppable cursor.
pub trait MeTTaReducer {
    fn begin(
        &self,
        expression: Atom,
        context: EvaluationContext,
    ) -> Result<Box<dyn EvaluationCursor + '_>>;
}

/// A resumable evaluation in progress.
pub trait EvaluationCursor {
    fn step(&mut self, budget: &mut Budget) -> Result<EvalStep>;
}

/// Compiled MORK-native reducer (scaffold: always deoptimizes for now).
#[derive(Debug, Default, Clone, Copy)]
pub struct MorkReducer;

impl MorkReducer {
    pub fn new() -> Self {
        Self
    }
}

impl MeTTaReducer for MorkReducer {
    fn begin(
        &self,
        expression: Atom,
        _context: EvaluationContext,
    ) -> Result<Box<dyn EvaluationCursor + '_>> {
        Ok(Box::new(MorkCursor {
            expression: Some(expression),
        }))
    }
}

struct MorkCursor {
    expression: Option<Atom>,
}

impl EvaluationCursor for MorkCursor {
    fn step(&mut self, _budget: &mut Budget) -> Result<EvalStep> {
        match self.expression.take() {
            // Compilation onto the kernel rewrite engine is roadmap 10.2+; until
            // then every expression is handed to the reference interpreter.
            Some(_atom) => Ok(EvalStep::Deopt(DeoptReason::NotCompiledYet)),
            None => Ok(EvalStep::Complete),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn mork_reducer_deoptimizes() {
        let reducer = MorkReducer::new();
        let mut cursor = reducer
            .begin(Atom::sym("foo"), EvaluationContext::default())
            .unwrap();
        let mut budget = Budget::unbounded();
        assert_eq!(
            cursor.step(&mut budget).unwrap(),
            EvalStep::Deopt(DeoptReason::NotCompiledYet)
        );
        assert_eq!(cursor.step(&mut budget).unwrap(), EvalStep::Complete);
    }
}
