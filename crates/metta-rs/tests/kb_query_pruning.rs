//! Structural KB-query pruning: a query whose ground sub-terms come after a
//! variable (the DAS `(EVALUATION (PREDICATE $p) (CONCEPT c))` shape) must prune
//! on the ground object, not scan the whole relation. Asserts correctness plus
//! the candidate-visit count (the acceleration), and that prefix-ground queries
//! do not regress.

use hyperon_atom::Atom;
use hyperon_space::{Space, SpaceMut};
use metta_rs::{counters, MorkSpace};

fn eval_fact(p: &str, c: &str) -> Atom {
    Atom::expr([
        Atom::sym("EVALUATION"),
        Atom::expr([Atom::sym("PREDICATE"), Atom::sym(p)]),
        Atom::expr([Atom::sym("CONCEPT"), Atom::sym(c)]),
    ])
}

const PREDS: usize = 20;
const CONCEPTS: usize = 50;

fn loaded_kb() -> MorkSpace {
    let mut space = MorkSpace::standalone();
    for k in 0..PREDS {
        for j in 0..CONCEPTS {
            space.add(eval_fact(&format!("p{k}"), &format!("c{j}")));
        }
    }
    space
}

#[test]
fn variable_in_middle_query_prunes_on_object() {
    let space = loaded_kb();
    // (EVALUATION (PREDICATE $p) (CONCEPT c0)): fixed object, variable predicate.
    let query = Atom::expr([
        Atom::sym("EVALUATION"),
        Atom::expr([Atom::sym("PREDICATE"), Atom::var("p")]),
        Atom::expr([Atom::sym("CONCEPT"), Atom::sym("c0")]),
    ]);
    counters::reset();
    let results = space.query(&query);
    let cands = counters::snapshot().candidates_visited;
    eprintln!("variable-in-middle: results={}, candidates_visited={cands}", results.len());

    assert_eq!(results.len(), PREDS, "one match per predicate for object c0");
    // The win: prune on the ground object instead of scanning the whole relation
    // (PREDS*CONCEPTS). Allow generous slack but well below the full scan.
    assert!(
        cands <= (PREDS as u64) * 2,
        "expected pruning to ~{PREDS} candidates, got {cands} (full relation = {})",
        PREDS * CONCEPTS
    );
}

#[test]
fn prefix_ground_query_does_not_regress() {
    let space = loaded_kb();
    // (EVALUATION (PREDICATE p0) (CONCEPT $c)): ground prefix, variable object.
    let query = Atom::expr([
        Atom::sym("EVALUATION"),
        Atom::expr([Atom::sym("PREDICATE"), Atom::sym("p0")]),
        Atom::expr([Atom::sym("CONCEPT"), Atom::var("c")]),
    ]);
    counters::reset();
    let results = space.query(&query);
    let cands = counters::snapshot().candidates_visited;
    eprintln!("prefix-ground: results={}, candidates_visited={cands}", results.len());

    assert_eq!(results.len(), CONCEPTS, "one match per concept under p0");
    // Prefix-ground already prunes to p0's subtree; must stay tight.
    assert!(cands <= (CONCEPTS as u64) * 2, "prefix-ground should stay ~{CONCEPTS}, got {cands}");
}
