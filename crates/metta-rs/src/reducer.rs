//! Tiered MORK-native reducer interfaces (Deliverable B).
//!
//! This phase ships the *interfaces* and a `MorkReducer` that always
//! deoptimizes: compiling MeTTa reduction into MORK's rewrite engine is a later
//! deliverable. The differential harness wires `ReferenceReducer` (the canonical
//! interpreter) and a `TieredReducer` around these types; until compilation
//! lands, every reduction falls back to the reference path.

use hyperon_atom::Atom;

use crate::error::Result;

/// One observable step of an evaluation cursor.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EvalStep {
    /// A fully reduced result atom.
    Result(Atom),
    /// The compiled reducer cannot handle the current state; the tiered runtime
    /// must hand control to the reference interpreter.
    Deopt(String),
    /// Evaluation is complete.
    Complete,
}

/// Begins evaluating an expression, producing a steppable cursor.
pub trait MeTTaReducer {
    fn begin(&self, expression: Atom) -> Result<Box<dyn EvaluationCursor>>;
}

/// A resumable evaluation in progress.
pub trait EvaluationCursor {
    fn step(&mut self) -> Result<EvalStep>;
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
    fn begin(&self, expression: Atom) -> Result<Box<dyn EvaluationCursor>> {
        Ok(Box::new(MorkCursor {
            expression: Some(expression),
        }))
    }
}

struct MorkCursor {
    expression: Option<Atom>,
}

impl EvaluationCursor for MorkCursor {
    fn step(&mut self) -> Result<EvalStep> {
        match self.expression.take() {
            Some(atom) => Ok(EvalStep::Deopt(format!(
                "MORK-native reduction not implemented for {atom}"
            ))),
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
        let mut cursor = reducer.begin(Atom::sym("foo")).unwrap();
        assert!(matches!(cursor.step().unwrap(), EvalStep::Deopt(_)));
        assert_eq!(cursor.step().unwrap(), EvalStep::Complete);
    }
}
