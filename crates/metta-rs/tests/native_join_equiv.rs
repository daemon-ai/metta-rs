//! Differential equivalence: the selectivity-ordered native join
//! (`MorkSpace::query` on a `(, ...)` conjunction) must produce exactly the same
//! result multiset as Hyperon's `complex_query` fold in the original factor
//! order (`MorkSpace::query_unordered`) on the same space. This isolates the
//! planner: identical matcher, identical merge, only evaluation order differs,
//! so any divergence is a planner bug.

use hyperon_atom::matcher::{Bindings, BindingsSet};
use hyperon_atom::{Atom, VariableAtom};
use hyperon_space::{Space, SpaceMut};
use metta_rs::MorkSpace;
use proptest::prelude::*;

fn node(i: u8) -> Atom {
    Atom::sym(format!("n{i}"))
}

fn edge(src: u8, dst: u8) -> Atom {
    Atom::expr([Atom::sym("e"), node(src), node(dst)])
}

/// A space holding the directed edges `(e nSRC nDST)`.
fn space_with_edges(edges: &[(u8, u8)]) -> MorkSpace {
    let mut space = MorkSpace::standalone();
    for &(s, d) in edges {
        space.add(edge(s, d));
    }
    space
}

/// Variables occurring in `query`, in a stable sorted order.
fn query_vars(query: &Atom) -> Vec<VariableAtom> {
    let mut vars: Vec<VariableAtom> =
        query.iter().filter_type::<&VariableAtom>().cloned().collect();
    vars.sort_by(|a, b| a.name().cmp(&b.name()));
    vars.dedup();
    vars
}

/// Canonical, order-independent view of one binding over `vars`.
fn canonical(bindings: &Bindings, vars: &[VariableAtom]) -> String {
    let mut parts: Vec<String> = vars
        .iter()
        .map(|v| {
            let value = bindings
                .resolve(v)
                .map(|a| a.to_string())
                .unwrap_or_else(|| "<unbound>".to_string());
            format!("{}={}", v.name(), value)
        })
        .collect();
    parts.sort();
    parts.join(";")
}

/// Sorted multiset of canonical bindings.
fn multiset(set: BindingsSet, vars: &[VariableAtom]) -> Vec<String> {
    let mut rows: Vec<String> = set.into_iter().map(|b| canonical(&b, vars)).collect();
    rows.sort();
    rows
}

fn assert_join_matches_reference(space: &MorkSpace, conjunction: &Atom) {
    let vars = query_vars(conjunction);
    let native = multiset(space.query(conjunction), &vars);
    let reference = multiset(space.query_unordered(conjunction), &vars);
    assert_eq!(
        native, reference,
        "native join diverged from complex_query for {conjunction}"
    );
}

fn conj(factors: Vec<Atom>) -> Atom {
    let mut children = vec![Atom::sym(",")];
    children.extend(factors);
    Atom::expr(children)
}

// --- deterministic cases ---------------------------------------------------

fn triangle_space() -> MorkSpace {
    // 0->1->2->0 plus some chords, so chains/cycles have real and empty results.
    space_with_edges(&[(0, 1), (1, 2), (2, 0), (0, 2), (1, 3), (3, 1)])
}

#[test]
fn two_way_chain() {
    let s = triangle_space();
    let c = conj(vec![
        Atom::expr([Atom::sym("e"), Atom::var("a"), Atom::var("b")]),
        Atom::expr([Atom::sym("e"), Atom::var("b"), Atom::var("c")]),
    ]);
    assert_join_matches_reference(&s, &c);
}

#[test]
fn three_way_chain() {
    let s = triangle_space();
    let c = conj(vec![
        Atom::expr([Atom::sym("e"), Atom::var("a"), Atom::var("b")]),
        Atom::expr([Atom::sym("e"), Atom::var("b"), Atom::var("c")]),
        Atom::expr([Atom::sym("e"), Atom::var("c"), Atom::var("d")]),
    ]);
    assert_join_matches_reference(&s, &c);
}

#[test]
fn star() {
    let s = triangle_space();
    // common center $a out to three endpoints.
    let c = conj(vec![
        Atom::expr([Atom::sym("e"), Atom::var("a"), Atom::var("b")]),
        Atom::expr([Atom::sym("e"), Atom::var("a"), Atom::var("c")]),
        Atom::expr([Atom::sym("e"), Atom::var("a"), Atom::var("d")]),
    ]);
    assert_join_matches_reference(&s, &c);
}

#[test]
fn cycle() {
    let s = triangle_space();
    let c = conj(vec![
        Atom::expr([Atom::sym("e"), Atom::var("a"), Atom::var("b")]),
        Atom::expr([Atom::sym("e"), Atom::var("b"), Atom::var("c")]),
        Atom::expr([Atom::sym("e"), Atom::var("c"), Atom::var("a")]),
    ]);
    assert_join_matches_reference(&s, &c);
}

#[test]
fn disconnected_cartesian() {
    let s = triangle_space();
    let c = conj(vec![
        Atom::expr([Atom::sym("e"), Atom::var("a"), Atom::var("b")]),
        Atom::expr([Atom::sym("e"), Atom::var("c"), Atom::var("d")]),
    ]);
    assert_join_matches_reference(&s, &c);
}

#[test]
fn anchored_and_negative() {
    let s = triangle_space();
    // anchored: an edge out of n0 then onward.
    assert_join_matches_reference(
        &s,
        &conj(vec![
            Atom::expr([Atom::sym("e"), node(0), Atom::var("b")]),
            Atom::expr([Atom::sym("e"), Atom::var("b"), Atom::var("c")]),
        ]),
    );
    // negative: no edge into n0 from n0 (self-loop chain that doesn't exist).
    assert_join_matches_reference(
        &s,
        &conj(vec![
            Atom::expr([Atom::sym("e"), node(0), node(0)]),
            Atom::expr([Atom::sym("e"), Atom::var("x"), node(0)]),
        ]),
    );
}

#[test]
fn single_factor_conjunction() {
    let s = triangle_space();
    let c = conj(vec![Atom::expr([Atom::sym("e"), node(0), Atom::var("b")])]);
    assert_join_matches_reference(&s, &c);
}

#[test]
fn nested_conjunction_is_opaque() {
    // `(, a (, b c))` -- the inner comma is matched literally (not expanded) by
    // both paths; they must agree regardless.
    let s = triangle_space();
    let inner = conj(vec![
        Atom::expr([Atom::sym("e"), Atom::var("b"), Atom::var("c")]),
        Atom::expr([Atom::sym("e"), Atom::var("c"), Atom::var("a")]),
    ]);
    let c = conj(vec![Atom::expr([Atom::sym("e"), Atom::var("a"), Atom::var("b")]), inner]);
    assert_join_matches_reference(&s, &c);
}

// --- property: native join == complex_query over random graphs/conjunctions --

fn term_strategy() -> impl Strategy<Value = Atom> {
    prop_oneof![
        Just(Atom::var("a")),
        Just(Atom::var("b")),
        Just(Atom::var("c")),
        (0u8..4).prop_map(node),
    ]
}

fn factor_strategy() -> impl Strategy<Value = Atom> {
    (term_strategy(), term_strategy())
        .prop_map(|(s, d)| Atom::expr([Atom::sym("e"), s, d]))
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(2000))]

    #[test]
    fn native_join_equals_complex_query(
        edges in prop::collection::vec((0u8..4, 0u8..4), 0..12),
        factors in prop::collection::vec(factor_strategy(), 1..5),
    ) {
        let space = space_with_edges(&edges);
        let conjunction = conj(factors);
        let vars = query_vars(&conjunction);
        let native = multiset(space.query(&conjunction), &vars);
        let reference = multiset(space.query_unordered(&conjunction), &vars);
        prop_assert_eq!(native, reference, "diverged for {}", conjunction);
    }
}
