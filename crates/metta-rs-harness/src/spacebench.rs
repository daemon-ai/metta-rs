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

/// Memory footprint of loading `n` relational facts into a fresh space.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LoadStats {
    pub backend: Backend,
    pub n: u64,
    /// Live bytes retained by the loaded space (delta across the load).
    pub live_bytes: usize,
    /// Process peak RSS in kB after the load, if available.
    pub peak_rss_kb: Option<u64>,
}

impl LoadStats {
    pub fn bytes_per_atom(&self) -> f64 {
        if self.n == 0 {
            0.0
        } else {
            self.live_bytes as f64 / self.n as f64
        }
    }
}

/// Measure the retained heap of loading `n` facts for `backend`. The space is
/// held alive across the measurement and dropped afterwards.
pub fn measure_load(backend: Backend, n: u64) -> LoadStats {
    crate::meter::reset_peak();
    let before = crate::meter::live_bytes();
    let space = loaded_space(backend, n);
    let after = crate::meter::live_bytes();
    let stats = LoadStats {
        backend,
        n,
        live_bytes: after.saturating_sub(before),
        peak_rss_kb: crate::meter::peak_rss_kb(),
    };
    drop(space);
    stats
}
