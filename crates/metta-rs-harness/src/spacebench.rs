//! Space-level query benchmark: measure `Space::query` directly (bypassing the
//! interpreter) across query-selectivity patterns, to show how the native
//! indexed query scales with stored size for each backend.

use std::time::Instant;

use hyperon::space::grounding::GroundingSpace;
use hyperon_atom::{Atom, VariableAtom};
use hyperon_space::{DynSpace, Space, SpaceMut};
use metta_rs::MorkSpace;
use serde::{Deserialize, Serialize};

use crate::backend::Backend;

/// Query-selectivity patterns over a relation `(edge sI vI)`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Pattern {
    /// `(edge s0 v0)` — exact ground lookup. Expected results: 1.
    ExactGround,
    /// `(edge s0 $y)` — anchored, one variable. Expected results: 1.
    AnchoredOneVar,
    /// `(edge $x $y)` — broad scan. Expected results: N (output-sensitive).
    Broad,
    /// `(edge missing $y)` — known to have no match. Expected results: 0.
    Negative,
}

impl Pattern {
    pub fn id(&self) -> &'static str {
        match self {
            Pattern::ExactGround => "exact",
            Pattern::AnchoredOneVar => "anchored",
            Pattern::Broad => "broad",
            Pattern::Negative => "negative",
        }
    }

    pub fn all() -> [Pattern; 4] {
        [
            Pattern::ExactGround,
            Pattern::AnchoredOneVar,
            Pattern::Broad,
            Pattern::Negative,
        ]
    }

    fn query(&self) -> Atom {
        let y = || Atom::Variable(VariableAtom::new("y"));
        let x = || Atom::Variable(VariableAtom::new("x"));
        match self {
            Pattern::ExactGround => {
                Atom::expr([Atom::sym("edge"), Atom::sym("s0"), Atom::sym("v0")])
            }
            Pattern::AnchoredOneVar => Atom::expr([Atom::sym("edge"), Atom::sym("s0"), y()]),
            Pattern::Broad => Atom::expr([Atom::sym("edge"), x(), y()]),
            Pattern::Negative => Atom::expr([Atom::sym("edge"), Atom::sym("missing"), y()]),
        }
    }

    /// Known result cardinality for `n` stored facts.
    pub fn expected(&self, n: u64) -> usize {
        match self {
            Pattern::ExactGround | Pattern::AnchoredOneVar => 1,
            Pattern::Broad => n as usize,
            Pattern::Negative => 0,
        }
    }

    /// Whether anchored/exact scaling should stay ~flat (these are gated).
    pub fn is_anchored(&self) -> bool {
        matches!(self, Pattern::ExactGround | Pattern::AnchoredOneVar)
    }
}

/// One measured Space-query sample.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SpaceSample {
    pub backend: Backend,
    pub pattern: String,
    pub n: u64,
    pub wall_us: u64,
    pub results: usize,
}

fn build_space(backend: Backend) -> DynSpace {
    match backend {
        Backend::ReferenceGrounding => GroundingSpace::new().into(),
        _ => MorkSpace::standalone().into(),
    }
}

/// Load `n` relational facts `(edge sI vI)` into a fresh space for `backend`.
pub fn loaded_space(backend: Backend, n: u64) -> DynSpace {
    let space = build_space(backend);
    {
        let mut s = space.borrow_mut();
        for i in 0..n {
            s.add(Atom::expr([
                Atom::sym("edge"),
                Atom::sym(format!("s{i}")),
                Atom::sym(format!("v{i}")),
            ]));
        }
    }
    space
}

/// Time one query against `space`, returning microseconds and result count.
pub fn time_query(space: &DynSpace, pattern: Pattern) -> (u64, usize) {
    let query = pattern.query();
    let start = Instant::now();
    let results = space.borrow().query(&query).into_iter().count();
    (start.elapsed().as_micros() as u64, results)
}
