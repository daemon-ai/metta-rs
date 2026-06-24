//! Parameterized Space conformance: the same operation sequence must produce
//! identical observations on `GroundingSpace` (RG) and `MorkSpace` (RM).

use hyperon::space::grounding::GroundingSpace;
use hyperon_atom::{Atom, VariableAtom};
use hyperon_space::{Space, SpaceMut};
use metta_rs::MorkSpace;

#[derive(Debug, PartialEq, Eq)]
struct Observations {
    count_after_add: Option<usize>,
    edge_x: Vec<String>,
    a_results: usize,
    count_after_remove: Option<usize>,
    a_results_after_remove: usize,
}

fn resolved<S: Space>(space: &S, query: &Atom, var: &VariableAtom) -> Vec<String> {
    let mut out: Vec<String> = space
        .query(query)
        .into_iter()
        .filter_map(|b| b.resolve(var).map(|a| a.to_string()))
        .collect();
    out.sort();
    out
}

fn run_ops<S: SpaceMut>(space: &mut S) -> Observations {
    let a = Atom::sym("A");
    let edge_ab = Atom::expr([Atom::sym("edge"), Atom::sym("a"), Atom::sym("b")]);
    let edge_ac = Atom::expr([Atom::sym("edge"), Atom::sym("a"), Atom::sym("c")]);

    // Duplicate A is added twice to exercise multiplicity.
    space.add(a.clone());
    space.add(edge_ab);
    space.add(edge_ac);
    space.add(a.clone());

    let count_after_add = space.atom_count();

    let x = VariableAtom::new("x");
    let edge_query = Atom::expr([Atom::sym("edge"), Atom::sym("a"), Atom::Variable(x.clone())]);
    let edge_x = resolved(space, &edge_query, &x);

    let a_results = space.query(&a).into_iter().count();

    // Remove ONE occurrence of the duplicated A.
    space.remove(&a);
    let count_after_remove = space.atom_count();
    let a_results_after_remove = space.query(&a).into_iter().count();

    Observations {
        count_after_add,
        edge_x,
        a_results,
        count_after_remove,
        a_results_after_remove,
    }
}

#[test]
fn morkspace_matches_groundingspace() {
    let mut grounding = GroundingSpace::new();
    let mut mork = MorkSpace::standalone();

    let rg = run_ops(&mut grounding);
    let rm = run_ops(&mut mork);

    assert_eq!(rg, rm, "MorkSpace must match GroundingSpace observations");

    // Spot-check absolute expectations too (not just parity).
    assert_eq!(rm.count_after_add, Some(4));
    assert_eq!(rm.edge_x, vec!["b".to_string(), "c".to_string()]);
    assert_eq!(rm.a_results, 2);
    assert_eq!(rm.count_after_remove, Some(3));
    assert_eq!(rm.a_results_after_remove, 1);
}
