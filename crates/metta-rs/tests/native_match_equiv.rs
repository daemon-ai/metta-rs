//! Differential equivalence: the native byte-unification matcher must agree
//! with Hyperon's `match_atoms` for every (query pattern, ground candidate)
//! pair. This is the correctness gate that licenses adopting the native path
//! for the indexed (fully-ground) class in `MorkSpace::single_query`.

use std::collections::{BTreeMap, HashSet};

use hyperon_atom::matcher::{match_atoms, Bindings};
use hyperon_atom::{Atom, VariableAtom};
use metta_rs::codec;
use metta_rs::grounded::GroundedRegistry;
use metta_rs::native::{native_match, NativeOutcome};
use proptest::prelude::*;

/// Resolve every query variable in `bindings` to a concrete atom, keyed by
/// variable name -- a representation-independent view for comparison.
fn resolved(bindings: &Bindings, query_vars: &HashSet<&VariableAtom>) -> BTreeMap<String, Option<Atom>> {
    query_vars
        .iter()
        .map(|v| (v.name(), bindings.resolve(v)))
        .collect()
}

fn query_vars_of(query: &Atom) -> HashSet<&VariableAtom> {
    query.iter().filter_type::<&VariableAtom>().collect()
}

/// Run both matchers on `query` vs a **ground** `candidate` and assert they
/// agree (match/no-match and, on a match, the bindings of the query's vars).
fn assert_equivalent(query: &Atom, candidate: &Atom) {
    let mut reg = GroundedRegistry::new();
    let candidate_bytes = codec::encode(candidate, &mut reg).expect("ground candidate encodes").into_bytes();
    let (query_bytes, query_var_order) = codec::encode_query_bytes(query).expect("query encodes");

    let query_vars = query_vars_of(query);

    let native = match native_match(&query_bytes, &query_var_order, &candidate_bytes, &reg) {
        NativeOutcome::Matched(b) => Some(b.narrow_vars(&query_vars)),
        NativeOutcome::NoMatch => None,
        NativeOutcome::Unsupported => {
            // For a ground candidate the native path must reach a verdict; an
            // Unsupported here is a real defect (not a benign fallback).
            panic!("native_match returned Unsupported for ground candidate: {query} vs {candidate}");
        }
    };

    // A ground candidate yields at most one match from `match_atoms`.
    let reference: Vec<Bindings> = match_atoms(candidate, query)
        .map(|b| b.narrow_vars(&query_vars))
        .collect();

    match native {
        None => assert!(
            reference.is_empty(),
            "native NoMatch but match_atoms matched: {query} vs {candidate} -> {reference:?}"
        ),
        Some(native_bindings) => {
            assert_eq!(
                reference.len(),
                1,
                "native matched but match_atoms gave {} results: {query} vs {candidate}",
                reference.len()
            );
            assert_eq!(
                resolved(&native_bindings, &query_vars),
                resolved(&reference[0], &query_vars),
                "binding mismatch: {query} vs {candidate}"
            );
        }
    }
}

// --- deterministic edge cases ---------------------------------------------

#[test]
fn exact_match() {
    let a = Atom::expr([Atom::sym("k"), Atom::sym("s0")]);
    assert_equivalent(&a, &a);
}

#[test]
fn no_match_distinct_symbol() {
    assert_equivalent(
        &Atom::expr([Atom::sym("k"), Atom::sym("s0")]),
        &Atom::expr([Atom::sym("k"), Atom::sym("s1")]),
    );
}

#[test]
fn variable_binding() {
    assert_equivalent(
        &Atom::expr([Atom::sym("k"), Atom::var("x")]),
        &Atom::expr([Atom::sym("k"), Atom::sym("s7")]),
    );
}

#[test]
fn repeated_variable_consistent_and_inconsistent() {
    let q = Atom::expr([Atom::sym("p"), Atom::var("x"), Atom::var("x")]);
    assert_equivalent(&q, &Atom::expr([Atom::sym("p"), Atom::sym("a"), Atom::sym("a")]));
    assert_equivalent(&q, &Atom::expr([Atom::sym("p"), Atom::sym("a"), Atom::sym("b")]));
}

#[test]
fn bare_variable() {
    assert_equivalent(&Atom::var("x"), &Atom::expr([Atom::sym("foo"), Atom::sym("bar")]));
}

#[test]
fn nested_subexpression_binding() {
    assert_equivalent(
        &Atom::expr([Atom::sym("k"), Atom::var("x")]),
        &Atom::expr([Atom::sym("k"), Atom::expr([Atom::sym("a"), Atom::sym("b")])]),
    );
}

#[test]
fn arity_mismatch() {
    assert_equivalent(
        &Atom::expr([Atom::sym("k"), Atom::var("x")]),
        &Atom::expr([Atom::sym("k"), Atom::sym("a"), Atom::sym("b")]),
    );
}

#[test]
fn two_variables() {
    assert_equivalent(
        &Atom::expr([Atom::sym("pair"), Atom::var("x"), Atom::var("y")]),
        &Atom::expr([Atom::sym("pair"), Atom::sym("a"), Atom::sym("b")]),
    );
}

// --- property: native == match_atoms over random ground candidates ---------

fn ground_strategy() -> impl Strategy<Value = Atom> {
    let leaf = prop_oneof![
        Just(Atom::sym("a")),
        Just(Atom::sym("b")),
        Just(Atom::sym("c")),
        Just(Atom::sym("p")),
        Just(Atom::sym("q")),
        Just(Atom::sym("k")),
    ];
    leaf.prop_recursive(3, 24, 3, |inner| {
        prop::collection::vec(inner, 1..4).prop_map(Atom::expr)
    })
}

fn query_strategy() -> impl Strategy<Value = Atom> {
    let leaf = prop_oneof![
        Just(Atom::sym("a")),
        Just(Atom::sym("b")),
        Just(Atom::sym("c")),
        Just(Atom::sym("p")),
        Just(Atom::sym("q")),
        Just(Atom::sym("k")),
        Just(Atom::var("x")),
        Just(Atom::var("y")),
        Just(Atom::var("z")),
    ];
    leaf.prop_recursive(3, 24, 3, |inner| {
        prop::collection::vec(inner, 1..4).prop_map(Atom::expr)
    })
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(4000))]

    #[test]
    fn native_equals_match_atoms(candidate in ground_strategy(), query in query_strategy()) {
        assert_equivalent(&query, &candidate);
    }
}
