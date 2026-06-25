//! In-MORK bulk relational derivation (T5).
//!
//! MORK's kernel rewrites every match of a pattern in one set-at-a-time pass, so
//! computing a transitive closure by forward-chaining to a fixpoint is
//! dramatically faster than the reference interpreter's demand-driven
//! re-derivation (measured ~1.6e3-3.4e4x on reachability over a path-redundant
//! DAG). This module exposes that as a reusable, sound capability behind the
//! `reducer` feature; the auto-router ([`crate`] callers in the harness) uses it
//! to answer the canonical `(unique (reach src))` reachability idiom natively.
//!
//! Soundness: closure is **set-semantics** (a node is reachable or not), matching
//! MORK's set-based `PathMap`. Only symbol-named nodes are supported; anything
//! else returns `None` so the caller deopts to the reference.

use hyperon_atom::Atom;

use crate::codec;
use crate::grounded::GroundedRegistry;
use crate::kernel_adapter::{exec, expr, new_var, symbol, var_ref, KernelSpace, MAX_TAG_VALUE};
use crate::reducer::Budget;

/// The symbol name of `atom`, if it is a symbol whose name fits MORK's tag limit.
fn symbol_name(atom: &Atom) -> Option<&str> {
    match atom {
        Atom::Symbol(s) => {
            let name = s.name();
            if !name.is_empty() && name.len() <= MAX_TAG_VALUE {
                Some(name)
            } else {
                None
            }
        }
        _ => None,
    }
}

/// Reflexive-transitive reachable set from `src` over the binary relation given
/// by `edges`, computed by set-at-a-time forward-chaining in the MORK kernel.
///
/// Returns the reachable nodes (including `src` itself) as symbol atoms, or
/// `None` if `src` or any edge endpoint is not a plain symbol (unsupported --
/// the caller should deopt to the reference). The result is a **distinct** set,
/// so it matches a `(unique ...)`-wrapped reference query.
pub fn closure_reachable(edges: &[(Atom, Atom)], src: &Atom) -> Option<Vec<Atom>> {
    let src_name = symbol_name(src)?;

    let r = symbol("R");
    let mut kernel = KernelSpace::new();
    for (a, b) in edges {
        let an = symbol_name(a)?;
        let bn = symbol_name(b)?;
        kernel.insert_encoded(&expr(&[&r, &symbol(an), &symbol(bn)]));
    }

    // (, (R $x $z) (R $z $y)) -> (R $x $y)   [vars: x=0, z=1, y=2]
    let p1 = expr(&[&r, &new_var(), &new_var()]);
    let p2 = expr(&[&r, &var_ref(1), &new_var()]);
    let tpl = expr(&[&r, &var_ref(0), &var_ref(2)]);
    let rule = exec(&symbol("c"), &[&p1, &p2], &[&tpl]);

    kernel.run_to_fixpoint(
        &[&rule],
        &Budget {
            max_steps: 1_000_000,
            max_results: usize::MAX,
            deadline: None,
        },
    );

    // Extract R(src, *): every closure fact whose first argument is `src`.
    let registry = GroundedRegistry::new();
    let mut reachable: Vec<Atom> = Vec::new();
    let mut seen = std::collections::HashSet::new();
    seen.insert(src_name.to_string()); // reflexive: src reaches itself
    reachable.push(Atom::sym(src_name));
    for path in kernel.paths() {
        let Ok(Atom::Expression(e)) = codec::decode(&path, &registry) else { continue };
        let cs = e.children();
        if cs.len() == 3 {
            if let (Atom::Symbol(h), Atom::Symbol(x), Atom::Symbol(y)) = (&cs[0], &cs[1], &cs[2]) {
                if h.name() == "R" && x.name() == src_name && seen.insert(y.name().to_string()) {
                    reachable.push(Atom::sym(y.name()));
                }
            }
        }
    }
    Some(reachable)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sym(s: &str) -> Atom {
        Atom::sym(s)
    }

    fn edge(a: &str, b: &str) -> (Atom, Atom) {
        (sym(a), sym(b))
    }

    fn reachable_names(edges: &[(Atom, Atom)], src: &str) -> Vec<String> {
        let mut names: Vec<String> = closure_reachable(edges, &sym(src))
            .expect("symbol nodes are supported")
            .into_iter()
            .map(|a| a.to_string())
            .collect();
        names.sort();
        names
    }

    #[test]
    fn chain_reaches_all_successors_reflexively() {
        // k0 -> k1 -> k2 -> k3
        let edges = [edge("k0", "k1"), edge("k1", "k2"), edge("k2", "k3")];
        assert_eq!(reachable_names(&edges, "k0"), vec!["k0", "k1", "k2", "k3"]);
        assert_eq!(reachable_names(&edges, "k2"), vec!["k2", "k3"]);
    }

    #[test]
    fn fibonacci_dag_reaches_all_nodes_once() {
        // i -> i+1 and i -> i+2: many paths, but the reachable SET is {k0..k5}.
        let n = 5usize;
        let mut edges = Vec::new();
        for i in 0..n {
            edges.push(edge(&format!("k{i}"), &format!("k{}", i + 1)));
            if i + 2 <= n {
                edges.push(edge(&format!("k{i}"), &format!("k{}", i + 2)));
            }
        }
        let expected: Vec<String> = (0..=n).map(|i| format!("k{i}")).collect();
        let mut sorted_expected = expected.clone();
        sorted_expected.sort();
        assert_eq!(reachable_names(&edges, "k0"), sorted_expected);
    }

    #[test]
    fn non_symbol_node_is_unsupported() {
        let edges = [(Atom::sym("a"), Atom::value(7i64))];
        assert!(closure_reachable(&edges, &Atom::sym("a")).is_none());
    }
}
