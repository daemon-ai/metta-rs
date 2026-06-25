//! Native byte-level structural matching for the indexed (fully-ground) class.
//!
//! Instead of decoding a stored candidate back into a Hyperon [`Atom`] and
//! calling [`match_atoms`](hyperon_atom::matcher::match_atoms), this module
//! unifies the query's encoded bytes directly against the candidate's encoded
//! bytes using MORK's own structural unifier ([`mork_expr::unify`]). Only the
//! sub-terms bound to query variables are decoded.
//!
//! # Soundness boundary
//!
//! This path is sound **only for the indexed class** (see [`crate::store`]):
//! stored atoms with no variables and no grounded atoms, i.e. fully ground
//! symbol/expression trees. Concretely:
//!
//! - Symbol byte-equality is exactly Hyperon symbol equality; query variables
//!   bind ground sub-terms; repeated query variables are kept consistent by
//!   `unify`.
//! - Indexed candidates contain no grounded atoms, so `unify` never performs a
//!   grounded-vs-grounded *byte* equality test -- the one place byte unification
//!   would diverge from Hyperon's live / `PartialEq` / custom grounded match
//!   (our grounded ids are per-instance). A grounded *in the query* simply
//!   mismatches a ground symbol, exactly as `match_atoms` would reject it.
//! - Every sub-term bound to a query variable comes from a ground candidate, so
//!   it is ground and decodes correctly in isolation (an indexed atom has no
//!   variables, so there is no stored-variable scope to lose).
//!
//! Dynamic candidates (stored variables or groundeds) must stay on
//! `match_atoms`; this module is never invoked for them.

use std::cell::RefCell;
use std::collections::BTreeMap;

use hyperon_atom::matcher::Bindings;
use hyperon_atom::VariableAtom;
use mork_expr::{unify, Expr, ExprEnv, UnificationFailure};

use crate::codec;
use crate::grounded::GroundedRegistry;

/// Environment id for the query side passed to `unify`.
const QUERY_ENV: u8 = 0;
/// Environment id for the stored-candidate side passed to `unify`.
const CANDIDATE_ENV: u8 = 1;

thread_local! {
    /// Pool of reusable unification stacks, so the per-candidate `native_match`
    /// does not allocate a fresh `Vec` per indexed candidate (tens of thousands
    /// at join scale). `unify` drains the stack, so a returned buffer holds no
    /// dangling `ExprEnv` pointers between uses.
    static UNIFY_STACK_POOL: RefCell<Vec<Vec<(ExprEnv, ExprEnv)>>> =
        const { RefCell::new(Vec::new()) };
}

/// Outcome of matching a query against a single ground candidate.
#[derive(Debug)]
pub enum NativeOutcome {
    /// The query matched; carries the bindings for the query's variables.
    Matched(Bindings),
    /// The query provably does not match this candidate.
    NoMatch,
    /// Native matching could not be completed soundly; the caller should fall
    /// back to decode + `match_atoms` for this candidate.
    Unsupported,
}

/// Match `query` (whose encoding is `query_bytes`, with its distinct variables
/// listed in encode order as `query_var_order`) against a single **ground**
/// candidate whose encoding is `candidate_bytes`.
///
/// `registry` is used to decode any grounded sentinel in a bound sub-term; for
/// indexed candidates there are none, but it is threaded through for safety.
///
/// # Safety / lifetimes
///
/// `unify` reads (does not mutate) the two byte buffers via raw `Expr`
/// pointers; both slices must remain valid for the duration of this call (they
/// are borrowed for exactly the function scope).
pub fn native_match(
    query_bytes: &[u8],
    query_var_order: &[VariableAtom],
    candidate_bytes: &[u8],
    registry: &GroundedRegistry,
) -> NativeOutcome {
    let query_expr = Expr {
        ptr: query_bytes.as_ptr().cast_mut(),
    };
    let candidate_expr = Expr {
        ptr: candidate_bytes.as_ptr().cast_mut(),
    };

    let mut stack = UNIFY_STACK_POOL
        .with(|p| p.borrow_mut().pop())
        .unwrap_or_default();
    stack.clear();
    stack.push((
        ExprEnv::new(QUERY_ENV, query_expr),
        ExprEnv::new(CANDIDATE_ENV, candidate_expr),
    ));

    let unified = unify(&mut stack);
    // `unify` drains `stack`; return the (now empty) buffer to the pool for reuse.
    stack.clear();
    UNIFY_STACK_POOL.with(|p| p.borrow_mut().push(stack));

    let bindings_map: BTreeMap<(u8, u8), ExprEnv> = match unified {
        Ok(map) => map,
        Err(UnificationFailure::Difference(..)) => return NativeOutcome::NoMatch,
        // Occurs/MaxIter should not arise for a ground candidate; defer to the
        // reference matcher rather than risk an incorrect result.
        Err(_) => return NativeOutcome::Unsupported,
    };

    let mut bindings = Bindings::new();
    for (k, var) in query_var_order.iter().enumerate() {
        let Some(env) = bindings_map.get(&(QUERY_ENV, k as u8)) else {
            // An unbound query variable would mean the pattern did not fully
            // constrain this position; for a ground candidate that should not
            // happen, so fall back rather than emit a partial binding.
            return NativeOutcome::Unsupported;
        };

        // The bound sub-term is a self-delimiting slice into `candidate_bytes`.
        let span = env.subsexpr().span();
        let sub_bytes = unsafe { &*span };
        let atom = match codec::decode(sub_bytes, registry) {
            Ok(atom) => atom,
            Err(_) => return NativeOutcome::Unsupported,
        };

        bindings = match bindings.add_var_binding(var.clone(), atom) {
            Ok(bindings) => bindings,
            // Distinct query variables are added once each, so an
            // incompatibility here is unexpected; fall back to be safe.
            Err(_) => return NativeOutcome::Unsupported,
        };
    }

    NativeOutcome::Matched(bindings)
}

/// Decode `atom`, then re-encode it the same way the store does, returning the
/// resulting ground bytes -- a test/helper to build candidate buffers without
/// touching the trie. (Used by unit tests.)
#[cfg(test)]
fn ground_bytes(atom: &hyperon_atom::Atom, registry: &mut GroundedRegistry) -> Vec<u8> {
    codec::encode(atom, registry).unwrap().into_bytes()
}

#[cfg(test)]
mod tests {
    use super::*;
    use hyperon_atom::matcher::BindingsSet;
    use hyperon_atom::Atom;

    fn query_bytes_of(atom: &Atom) -> (Vec<u8>, Vec<VariableAtom>) {
        codec::encode_query_bytes(atom).unwrap()
    }

    fn matched(query: &Atom, candidate: &Atom) -> Option<Bindings> {
        let mut reg = GroundedRegistry::new();
        let cand_bytes = ground_bytes(candidate, &mut reg);
        let (q_bytes, q_vars) = query_bytes_of(query);
        match native_match(&q_bytes, &q_vars, &cand_bytes, &reg) {
            NativeOutcome::Matched(b) => Some(b),
            NativeOutcome::NoMatch => None,
            NativeOutcome::Unsupported => panic!("unexpected Unsupported"),
        }
    }

    #[test]
    fn exact_ground_match_binds_nothing() {
        let atom = Atom::expr([Atom::sym("k"), Atom::sym("s0")]);
        let b = matched(&atom, &atom).expect("should match");
        assert!(b.is_empty());
    }

    #[test]
    fn distinct_symbol_does_not_match() {
        let q = Atom::expr([Atom::sym("k"), Atom::sym("s0")]);
        let c = Atom::expr([Atom::sym("k"), Atom::sym("s1")]);
        assert!(matched(&q, &c).is_none());
    }

    #[test]
    fn variable_binds_ground_subterm() {
        let q = Atom::expr([Atom::sym("k"), Atom::var("x")]);
        let c = Atom::expr([Atom::sym("k"), Atom::sym("s7")]);
        let b = matched(&q, &c).expect("should match");
        assert_eq!(b.resolve(&VariableAtom::new("x")), Some(Atom::sym("s7")));
    }

    #[test]
    fn repeated_variable_must_be_consistent() {
        let q = Atom::expr([Atom::sym("p"), Atom::var("x"), Atom::var("x")]);
        let ok = Atom::expr([Atom::sym("p"), Atom::sym("a"), Atom::sym("a")]);
        let bad = Atom::expr([Atom::sym("p"), Atom::sym("a"), Atom::sym("b")]);
        let b = matched(&q, &ok).expect("consistent should match");
        assert_eq!(b.resolve(&VariableAtom::new("x")), Some(Atom::sym("a")));
        assert!(matched(&q, &bad).is_none(), "inconsistent must not match");
    }

    #[test]
    fn bare_variable_binds_whole_atom() {
        let q = Atom::var("x");
        let c = Atom::expr([Atom::sym("foo"), Atom::sym("bar")]);
        let b = matched(&q, &c).expect("should match");
        assert_eq!(b.resolve(&VariableAtom::new("x")), Some(c));
    }

    #[test]
    fn arity_mismatch_does_not_match() {
        let q = Atom::expr([Atom::sym("k"), Atom::var("x")]);
        let c = Atom::expr([Atom::sym("k"), Atom::sym("a"), Atom::sym("b")]);
        assert!(matched(&q, &c).is_none());
    }

    #[test]
    fn nested_variable_binds_subexpression() {
        let q = Atom::expr([Atom::sym("k"), Atom::var("x")]);
        let c = Atom::expr([Atom::sym("k"), Atom::expr([Atom::sym("a"), Atom::sym("b")])]);
        let b = matched(&q, &c).expect("should match");
        assert_eq!(
            b.resolve(&VariableAtom::new("x")),
            Some(Atom::expr([Atom::sym("a"), Atom::sym("b")]))
        );
    }

    #[test]
    fn grounded_query_does_not_match_ground_symbol() {
        // A grounded value in the query encodes to a sentinel symbol; it must
        // not match a real ground symbol candidate.
        let q = Atom::expr([Atom::sym("foo"), Atom::value(42i64)]);
        let c = Atom::expr([Atom::sym("foo"), Atom::sym("42")]);
        assert!(matched(&q, &c).is_none());
    }

    #[test]
    fn matched_as_bindings_set_is_single() {
        let q = Atom::expr([Atom::sym("k"), Atom::var("x")]);
        let c = Atom::expr([Atom::sym("k"), Atom::sym("s7")]);
        let b = matched(&q, &c).unwrap();
        let mut set = BindingsSet::empty();
        set.push(b);
        assert_eq!(set.len(), 1);
    }
}
