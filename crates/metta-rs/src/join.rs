//! Selectivity-ordered native join for top-level conjunctions.
//!
//! Hyperon's [`complex_query`](hyperon_space::complex_query) evaluates a
//! conjunction `(, f1 f2 ... fk)` as a fixed left-to-right nested-loop join: for
//! each accumulated binding it substitutes into the next factor and re-queries.
//! Because conjunction is commutative and [`Bindings::merge`] is
//! commutative/associative over compatible bindings, **the multiset of final
//! bindings is independent of factor order**. That lets us pick a *good* order
//! (most-constrained-first) for speed while producing exactly the same results.
//!
//! This module provides:
//! - [`plan_order`]: a pure, deterministic greedy planner (connectivity +
//!   per-factor cost), unit-tested without any store, and
//! - [`run_join`]: the executor, which replicates `complex_query`'s fold in the
//!   planned order, delegating per-factor matching to a caller-supplied closure
//!   (in practice the Phase 7 native `single_query`).

use std::collections::HashSet;

use hyperon_atom::matcher::{apply_bindings_to_atom_move, Bindings, BindingsSet};
use hyperon_atom::{Atom, VariableAtom};

/// Distinct variables occurring in `atom`.
fn vars_of(atom: &Atom) -> HashSet<VariableAtom> {
    atom.iter().filter_type::<&VariableAtom>().cloned().collect()
}

/// Order factor indices into a greedy left-deep join order: start with the
/// cheapest factor, then repeatedly extend with the cheapest factor that shares
/// a variable with the already-selected set (so it executes anchored); if no
/// remaining factor is connected (a disconnected/cartesian component), take the
/// cheapest remaining one. `cost` is an estimate of a factor's candidate count
/// (lower = more selective). Ties break by original index, so the order is
/// deterministic. The result is a permutation of `0..factors.len()`.
pub fn plan_order(factors: &[Atom], cost: impl Fn(&Atom) -> usize) -> Vec<usize> {
    let n = factors.len();
    let costs: Vec<usize> = factors.iter().map(&cost).collect();
    let var_sets: Vec<HashSet<VariableAtom>> = factors.iter().map(vars_of).collect();

    let mut order = Vec::with_capacity(n);
    let mut chosen = vec![false; n];
    let mut bound_vars: HashSet<VariableAtom> = HashSet::new();

    for _ in 0..n {
        let connected_exists = (0..n).any(|i| {
            !chosen[i] && var_sets[i].iter().any(|v| bound_vars.contains(v))
        });

        let mut best: Option<usize> = None;
        for i in 0..n {
            if chosen[i] {
                continue;
            }
            // When some connected factor exists, only consider connected ones,
            // so we never break a join into a cartesian product prematurely.
            if connected_exists && !var_sets[i].iter().any(|v| bound_vars.contains(v)) {
                continue;
            }
            match best {
                Some(b) if costs[i] >= costs[b] => {}
                _ => best = Some(i),
            }
        }

        let pick = best.expect("a remaining factor exists on every iteration");
        chosen[pick] = true;
        bound_vars.extend(var_sets[pick].iter().cloned());
        order.push(pick);
    }

    order
}

/// Execute the join over `factors` in `order`, delegating per-factor matching to
/// `single_query`. This is `complex_query`'s fold, reordered: the per-factor
/// results and the `merge` step are identical, so the result multiset matches
/// `complex_query` exactly (only evaluation order differs).
///
/// Returns the peak intermediate accumulator size alongside the result, so the
/// caller can report how much the ordering pruned.
pub fn run_join<F>(factors: &[Atom], order: &[usize], single_query: F) -> (BindingsSet, usize)
where
    F: Fn(&Atom) -> BindingsSet,
{
    let mut acc = BindingsSet::single();
    // Reused across factors: `next_acc` is swapped with `acc` each round (the
    // drained `acc` becomes the next empty `next_acc`), and `prevs` is a single
    // cleared-and-refilled buffer -- so a k-factor join allocates these O(1)
    // times, not O(k). The fold/merge are unchanged, so the multiset is identical.
    let mut next_acc = BindingsSet::empty();
    let mut prevs: Vec<Bindings> = Vec::new();
    let mut max_intermediate = acc.len();

    for &i in order {
        if acc.is_empty() {
            break;
        }
        let factor = &factors[i];
        prevs.clear();
        prevs.extend(acc.drain(..)); // `acc` is now empty; reused as next round's `next_acc`
        for prev in prevs.iter() {
            let substituted = apply_bindings_to_atom_move(factor.clone(), prev);
            let mut matches = single_query(&substituted);
            for next in matches.drain(..) {
                for merged in next.merge(prev) {
                    next_acc.push(merged);
                }
            }
        }
        std::mem::swap(&mut acc, &mut next_acc); // acc = results; next_acc = drained-empty buffer
        max_intermediate = max_intermediate.max(acc.len());
    }

    (acc, max_intermediate)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn var(name: &str) -> Atom {
        Atom::var(name)
    }

    #[test]
    fn cheapest_factor_goes_first() {
        // f0 cost 100 (x,y), f1 cost 1 (y) -> start f1, then connected f0.
        let factors = [
            Atom::expr([Atom::sym("a"), var("x"), var("y")]),
            Atom::expr([Atom::sym("b"), var("y")]),
        ];
        let costs = [100usize, 1];
        let order = plan_order(&factors, |f| {
            costs[factors.iter().position(|x| x == f).unwrap()]
        });
        assert_eq!(order, vec![1, 0]);
    }

    #[test]
    fn connectivity_is_preferred_over_a_cheaper_disconnected_factor() {
        // Start with the global cheapest (f1, cost 1, var y). Among the rest, f0
        // (var y) is connected and f2 (var z, cheaper) is not -> pick connected f0
        // before the cheaper-but-disconnected f2.
        let factors = [
            Atom::expr([Atom::sym("a"), var("x"), var("y")]), // cost 10, connected via y
            Atom::expr([Atom::sym("b"), var("y")]),           // cost 1
            Atom::expr([Atom::sym("c"), var("z")]),           // cost 2, disconnected
        ];
        let costs = [10usize, 1, 2];
        let order = plan_order(&factors, |f| {
            costs[factors.iter().position(|x| x == f).unwrap()]
        });
        assert_eq!(order, vec![1, 0, 2]);
    }

    #[test]
    fn order_is_a_permutation() {
        let factors = [
            Atom::expr([Atom::sym("a"), var("x")]),
            Atom::expr([Atom::sym("b"), var("x"), var("y")]),
            Atom::expr([Atom::sym("c"), var("y"), var("z")]),
            Atom::expr([Atom::sym("d"), var("z")]),
        ];
        let order = plan_order(&factors, |_| 1);
        let mut sorted = order.clone();
        sorted.sort_unstable();
        assert_eq!(sorted, vec![0, 1, 2, 3]);
    }

    #[test]
    fn single_factor_runs_the_query_once() {
        let factors = [Atom::expr([Atom::sym("p"), var("x")])];
        let order = plan_order(&factors, |_| 1);
        assert_eq!(order, vec![0]);
        let calls = std::cell::Cell::new(0);
        let (result, peak) = run_join(&factors, &order, |_q| {
            calls.set(calls.get() + 1);
            BindingsSet::single()
        });
        assert_eq!(calls.get(), 1);
        assert_eq!(result.len(), 1);
        assert_eq!(peak, 1);
    }

    #[test]
    fn empty_conjunction_is_single() {
        let factors: [Atom; 0] = [];
        let order = plan_order(&factors, |_| 1);
        assert!(order.is_empty());
        let (result, _) = run_join(&factors, &order, |_q| BindingsSet::single());
        assert!(result.is_single());
    }

    #[test]
    fn empty_factor_result_short_circuits() {
        let factors = [
            Atom::expr([Atom::sym("a"), var("x")]),
            Atom::expr([Atom::sym("b"), var("x")]),
        ];
        let order = vec![0, 1];
        let calls = std::cell::Cell::new(0);
        let (result, _) = run_join(&factors, &order, |_q| {
            calls.set(calls.get() + 1);
            BindingsSet::empty()
        });
        // First factor yields nothing -> second factor never queried.
        assert_eq!(calls.get(), 1);
        assert!(result.is_empty());
    }
}
