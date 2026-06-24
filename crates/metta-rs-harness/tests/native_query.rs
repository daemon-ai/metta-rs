//! Native indexed query: soundness (the class-split prefilter must never drop a
//! true match, including stored variable rules), pruning (anchored queries visit
//! a tiny candidate set), and RG-vs-RM parity on prefilter edge cases.

use hyperon_atom::{Atom, VariableAtom};
use hyperon_space::{Space, SpaceMut};
use metta_rs::MorkSpace;
use metta_rs_harness::{compare, run, Backend, SourceScenario};

/// Reduction parity (RG vs RM) for programs that stress the prefilter.
#[test]
fn prefilter_edge_cases_reach_parity() {
    let cases = [
        // Variable rule must be found by a ground query (the class-split bug guard).
        SourceScenario::new(
            "rule.recursion",
            "(= (count Z) Z)\n(= (count (S $n)) (S (count $n)))\n!(count (S (S Z)))",
        ),
        // Deep nesting in the ground prefix.
        SourceScenario::new(
            "deep.nesting",
            "(= (f (g (h $x))) (deep $x))\n!(f (g (h A)))",
        ),
        // Grounded value inside the stored lhs and the query.
        SourceScenario::new("grounded.in.prefix", "(= (n 42) ok)\n!(n 42)"),
        // Repeated variable: matching and non-matching.
        SourceScenario::new("repeated.match", "(= (p $x $x) yes)\n!(p A A)"),
        SourceScenario::new("repeated.nomatch", "(= (p $x $x) yes)\n!(p A B)"),
        // Mixed ground facts and a rule under the same head.
        SourceScenario::new(
            "mixed.facts.and.rule",
            "(= (lookup k1) v1)\n(= (lookup k2) v2)\n(= (lookup $k) fallback)\n!(lookup k1)",
        ),
    ];

    let mut failures = Vec::new();
    for scenario in cases {
        let rg = run(Backend::ReferenceGrounding, &scenario);
        let rm = run(Backend::ReferenceMork, &scenario);
        let divergences = compare(&rg, &rm);
        if !divergences.is_empty() {
            failures.push(format!("{}: {:?}", scenario.id, divergences));
        }
    }
    assert!(failures.is_empty(), "RG vs RM divergences:\n{}", failures.join("\n"));
}

/// An anchored query over many ground facts plus a variable rule must visit only
/// a tiny candidate set (proving prefiltering, not a silent full scan), and must
/// still return the correct binding.
#[test]
fn anchored_query_prunes_and_is_correct() {
    let mut space = MorkSpace::standalone();
    for i in 0..1000u64 {
        space.add(Atom::expr([
            Atom::sym("edge"),
            Atom::sym(format!("s{i}")),
            Atom::sym(format!("v{i}")),
        ]));
    }
    // A variable-bearing rule that does NOT match the edge query.
    space.add(Atom::expr([
        Atom::sym("="),
        Atom::expr([Atom::sym("f"), Atom::var("x")]),
        Atom::var("x"),
    ]));

    let y = VariableAtom::new("y");
    let query = Atom::expr([Atom::sym("edge"), Atom::sym("s0"), Atom::Variable(y.clone())]);

    // Pruning: candidate set is tiny (1 ground hit + 1 rule), not ~1000.
    let candidates = space.store().borrow().candidate_count(0, &query);
    assert!(candidates < 10, "expected heavy pruning, got {candidates}");

    // Correctness: exactly one binding, y -> v0.
    let results: Vec<String> = space
        .query(&query)
        .into_iter()
        .filter_map(|b| b.resolve(&y).map(|a| a.to_string()))
        .collect();
    assert_eq!(results, vec!["v0".to_string()]);
}

/// A query over purely indexed (ground) facts must be resolved by the native
/// byte-unification path, never falling back to decode + `match_atoms`. This
/// asserts the adopted path is actually exercised (the proptest in
/// `metta-rs/tests/native_match_equiv.rs` proves it equals `match_atoms`).
#[test]
fn indexed_query_uses_native_path_without_fallback() {
    metta_rs::counters::reset();
    let mut space = MorkSpace::standalone();
    for i in 0..200u64 {
        space.add(Atom::expr([
            Atom::sym("edge"),
            Atom::sym(format!("s{i}")),
            Atom::sym(format!("v{i}")),
        ]));
    }

    let y = VariableAtom::new("y");
    let query = Atom::expr([Atom::sym("edge"), Atom::sym("s5"), Atom::Variable(y.clone())]);
    let results: Vec<String> = space
        .query(&query)
        .into_iter()
        .filter_map(|b| b.resolve(&y).map(|a| a.to_string()))
        .collect();
    assert_eq!(results, vec!["v5".to_string()]);

    let counters = metta_rs::counters::snapshot();
    assert!(
        counters.native_matched >= 1,
        "native path should resolve indexed candidates: {counters:?}"
    );
    assert_eq!(
        counters.native_fallback, 0,
        "indexed candidates must not fall back to match_atoms: {counters:?}"
    );
}

/// A stored variable rule must be returned as a candidate for a ground query
/// whose ground prefix it does not share byte-for-byte.
#[test]
fn ground_query_finds_variable_rule() {
    let mut space = MorkSpace::standalone();
    space.add(Atom::expr([
        Atom::sym("="),
        Atom::expr([Atom::sym("count"), Atom::expr([Atom::sym("S"), Atom::var("n")])]),
        Atom::expr([Atom::sym("S"), Atom::expr([Atom::sym("count"), Atom::var("n")])]),
    ]));
    // Query the equation for (count (S (S Z))) — the stored rule diverges at $n.
    let x = VariableAtom::new("X");
    let query = Atom::expr([
        Atom::sym("="),
        Atom::expr([
            Atom::sym("count"),
            Atom::expr([Atom::sym("S"), Atom::expr([Atom::sym("S"), Atom::sym("Z")])]),
        ]),
        Atom::Variable(x.clone()),
    ]);
    let count = space.query(&query).into_iter().count();
    assert_eq!(count, 1, "variable rule must unify with the ground query");
}
