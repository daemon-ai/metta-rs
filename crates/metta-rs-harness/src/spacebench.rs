//! Space-level query benchmark: measure `Space::query` directly (bypassing the
//! interpreter) across query-selectivity patterns, to show how the native
//! indexed query scales with stored size for each backend.

use std::cell::RefCell;
use std::collections::HashSet;
use std::rc::Rc;
use std::time::Instant;

use hyperon::space::grounding::GroundingSpace;
use hyperon_atom::matcher::{match_atoms, BindingsSet};
use hyperon_atom::{Atom, VariableAtom};
use hyperon_space::{DynSpace, Space, SpaceMut};
use metta_rs::native::{self, NativeOutcome};
use metta_rs::{codec, MorkSpace, MorkStore};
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

/// Which matching strategy to time for the MORK store on indexed candidates.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MatchMode {
    /// Native byte-level unification (the adopted path).
    Native,
    /// Decode each candidate to an `Atom` and call `match_atoms` (the prior path).
    MatchAtoms,
}

impl MatchMode {
    pub fn id(&self) -> &'static str {
        match self {
            MatchMode::Native => "native",
            MatchMode::MatchAtoms => "match_atoms",
        }
    }
}

/// Build an RM (`MorkSpace`) loaded with `n` `PrefixShared` facts.
pub fn mork_loaded(n: u64) -> MorkSpace {
    let mut space = MorkSpace::standalone();
    for i in 0..n {
        space.add(Shape::PrefixShared.fact(i));
    }
    space
}

/// Time matching `pattern` against `space`'s indexed candidates under `mode`,
/// returning microseconds and the result count. This isolates the *matching*
/// cost (candidate enumeration + confirmation) for the two strategies, holding
/// the same candidate set fixed.
pub fn time_mork_match(space: &MorkSpace, pattern: Pattern, mode: MatchMode) -> (u64, usize) {
    let query = pattern.query();
    let namespace = space.namespace();
    let store_rc = space.store();
    let store = store_rc.borrow();
    let query_vars: HashSet<&VariableAtom> = query.iter().filter_type::<&VariableAtom>().collect();

    let start = Instant::now();
    let count = match mode {
        MatchMode::Native => {
            let (indexed, dynamic) = store.query_candidates_split(namespace, &query).unwrap();
            let mut result = BindingsSet::empty();
            if let Ok((query_bytes, query_var_order)) = codec::encode_query_bytes(&query) {
                for cand in &indexed {
                    if let NativeOutcome::Matched(b) =
                        native::native_match(&query_bytes, &query_var_order, cand, store.grounded())
                    {
                        result.push(b.narrow_vars(&query_vars));
                    }
                }
            }
            for (atom, _) in &dynamic {
                for b in match_atoms(atom, &query) {
                    result.push(b.narrow_vars(&query_vars));
                }
            }
            result.into_iter().count()
        }
        MatchMode::MatchAtoms => {
            let candidates = store.query_candidates(namespace, &query).unwrap();
            let mut result = BindingsSet::empty();
            for (atom, _) in &candidates {
                for b in match_atoms(atom, &query) {
                    result.push(b.narrow_vars(&query_vars));
                }
            }
            result.into_iter().count()
        }
    };
    (start.elapsed().as_micros() as u64, count)
}

/// Build a length-`n` chain relation `(e sI sI+1)` plus a single `(root s0)`
/// anchor, in a fresh `MorkSpace`. A chain has exactly one path from the root,
/// so a `k`-factor join returns exactly one result regardless of `n`.
pub fn join_chain_mork(n: u64) -> MorkSpace {
    let mut space = MorkSpace::standalone();
    load_join_chain(&mut space, n);
    space
}

/// Same chain relation in a fresh `GroundingSpace` (the RG baseline).
pub fn join_chain_grounding(n: u64) -> GroundingSpace {
    let mut space = GroundingSpace::new();
    load_join_chain(&mut space, n);
    space
}

fn load_join_chain<S: SpaceMut>(space: &mut S, n: u64) {
    space.add(Atom::expr([Atom::sym("root"), Atom::sym("s0")]));
    for i in 0..n {
        space.add(Atom::expr([
            Atom::sym("e"),
            Atom::sym(format!("s{i}")),
            Atom::sym(format!("s{}", i + 1)),
        ]));
    }
}

/// A `degree`-factor conjunction following the chain from the root, written in
/// **reversed** (worst-case) factor order: the broad edge factors come first and
/// the selective `root` anchor last, so an unordered left-to-right fold scans
/// broadly before it constrains. `degree` counts factors (>= 2): `root($v0)`
/// plus `degree-1` chained edges.
pub fn join_chain_query(degree: usize) -> Atom {
    let var = |k: usize| Atom::var(format!("v{k}"));
    let mut factors: Vec<Atom> = vec![Atom::expr([Atom::sym("root"), var(0)])];
    for i in 1..degree {
        factors.push(Atom::expr([Atom::sym("e"), var(i - 1), var(i)]));
    }
    factors.reverse();
    let mut children = vec![Atom::sym(",")];
    children.extend(factors);
    Atom::expr(children)
}

/// Time `MorkSpace::query` (native, planner-ordered join).
pub fn time_join_native(space: &MorkSpace, query: &Atom) -> (u64, usize) {
    let start = Instant::now();
    let count = space.query(query).into_iter().count();
    (start.elapsed().as_micros() as u64, count)
}

/// Time `MorkSpace::query_unordered` (complex_query fold, original factor order).
pub fn time_join_unordered(space: &MorkSpace, query: &Atom) -> (u64, usize) {
    let start = Instant::now();
    let count = space.query_unordered(query).into_iter().count();
    (start.elapsed().as_micros() as u64, count)
}

/// Time `GroundingSpace::query` (the RG baseline).
pub fn time_join_grounding(space: &GroundingSpace, query: &Atom) -> (u64, usize) {
    let start = Instant::now();
    let count = space.query(query).into_iter().count();
    (start.elapsed().as_micros() as u64, count)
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

/// Measure the retained heap of loading `n` `PrefixShared` facts for `backend`.
pub fn measure_load(backend: Backend, n: u64) -> LoadStats {
    measure_load_shaped(backend, Shape::PrefixShared, n)
}

/// Atom-shape distributions for the memory matrix. Memory-only (no query), so
/// these stress how each backend stores different structures rather than a
/// single prefix-friendly relation.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Shape {
    /// `(edge sI vI)` - shared head, distinct args (favorable to prefix sharing).
    PrefixShared,
    /// `(rXXXXXXXX sI vI)` - scrambled head per atom (low prefix sharing).
    RandomHeads,
    /// `(w a0 a1 .. a6)` - arity 8, all-distinct args.
    WideArity,
    /// `(l1 (l2 (l3 (l4 sI))))` - depth 4 nesting (shared spine).
    DeepNested,
    /// `(num <i64>)` - grounded numeric arg (always-dynamic class + registry).
    GroundedHeavy,
    /// `dup` repeated N times - duplicate accounting / occurrence ids.
    Duplicates,
    /// `(edge sI vI)` spread round-robin over namespaces (RM only; RG is single).
    MultiNamespace,
}

impl Shape {
    pub fn id(&self) -> &'static str {
        match self {
            Shape::PrefixShared => "prefix_shared",
            Shape::RandomHeads => "random_heads",
            Shape::WideArity => "wide_arity",
            Shape::DeepNested => "deep_nested",
            Shape::GroundedHeavy => "grounded_heavy",
            Shape::Duplicates => "duplicates",
            Shape::MultiNamespace => "multi_namespace",
        }
    }

    pub fn all() -> [Shape; 7] {
        [
            Shape::PrefixShared,
            Shape::RandomHeads,
            Shape::WideArity,
            Shape::DeepNested,
            Shape::GroundedHeavy,
            Shape::Duplicates,
            Shape::MultiNamespace,
        ]
    }

    pub fn from_id(s: &str) -> Option<Shape> {
        Shape::all().into_iter().find(|shape| shape.id() == s)
    }

    /// The atom stored at index `i` for this shape.
    pub fn fact(&self, i: u64) -> Atom {
        match self {
            Shape::PrefixShared | Shape::MultiNamespace => Atom::expr([
                Atom::sym("edge"),
                Atom::sym(format!("s{i}")),
                Atom::sym(format!("v{i}")),
            ]),
            Shape::RandomHeads => {
                // Spread the leading bytes so almost nothing shares a prefix.
                let scrambled = i.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ (i >> 29);
                Atom::expr([
                    Atom::sym(format!("r{scrambled:016x}")),
                    Atom::sym(format!("s{i}")),
                    Atom::sym(format!("v{i}")),
                ])
            }
            Shape::WideArity => {
                let mut children = vec![Atom::sym("w")];
                for j in 0..7 {
                    children.push(Atom::sym(format!("a{i}_{j}")));
                }
                Atom::expr(children)
            }
            Shape::DeepNested => Atom::expr([
                Atom::sym("l1"),
                Atom::expr([
                    Atom::sym("l2"),
                    Atom::expr([
                        Atom::sym("l3"),
                        Atom::expr([Atom::sym("l4"), Atom::sym(format!("s{i}"))]),
                    ]),
                ]),
            ]),
            Shape::GroundedHeavy => Atom::expr([Atom::sym("num"), Atom::value(i as i64)]),
            Shape::Duplicates => Atom::sym("dup"),
        }
    }
}

/// Stored path length (bytes) for one atom of `shape`: the encoded atom plus the
/// namespace/class/occurrence wrapper. This is the "logical" footprint per atom;
/// measured bytes/atom above it is PathMap node + registry overhead.
pub fn encoded_path_bytes(shape: Shape) -> usize {
    use metta_rs::{codec, grounded::GroundedRegistry, namespace};
    let mut reg = GroundedRegistry::new();
    match codec::encode(&shape.fact(0), &mut reg) {
        Ok(enc) => namespace::key(0, namespace::CLASS_INDEXED, enc.as_bytes(), 0).len(),
        Err(_) => 0,
    }
}

/// Number of namespaces used by the `MultiNamespace` shape (RM only).
const MULTI_NAMESPACE_COUNT: u64 = 100;

/// Build and hold `n` atoms of `shape` for `backend`. The returned vector keeps
/// the space(s) - and thus all retained allocations - alive until dropped.
fn loaded_shaped(backend: Backend, shape: Shape, n: u64) -> Vec<DynSpace> {
    match backend {
        Backend::ReferenceGrounding => {
            let space: DynSpace = GroundingSpace::new().into();
            {
                let mut s = space.borrow_mut();
                for i in 0..n {
                    s.add(shape.fact(i));
                }
            }
            vec![space]
        }
        _ if shape == Shape::MultiNamespace => {
            let store = Rc::new(RefCell::new(MorkStore::new()));
            let views: Vec<DynSpace> = (0..MULTI_NAMESPACE_COUNT)
                .map(|ns| MorkSpace::new(Rc::clone(&store), ns).into())
                .collect();
            for i in 0..n {
                let view = &views[(i % MULTI_NAMESPACE_COUNT) as usize];
                view.borrow_mut().add(shape.fact(i));
            }
            views
        }
        _ => {
            let space: DynSpace = MorkSpace::standalone().into();
            {
                let mut s = space.borrow_mut();
                for i in 0..n {
                    s.add(shape.fact(i));
                }
            }
            vec![space]
        }
    }
}

/// Measure retained heap of loading `n` atoms of `shape` for `backend`.
pub fn measure_load_shaped(backend: Backend, shape: Shape, n: u64) -> LoadStats {
    crate::meter::reset_peak();
    let before = crate::meter::live_bytes();
    let held = loaded_shaped(backend, shape, n);
    let after = crate::meter::live_bytes();
    let stats = LoadStats {
        backend,
        n,
        live_bytes: after.saturating_sub(before),
        peak_rss_kb: crate::meter::peak_rss_kb(),
    };
    drop(held);
    stats
}
