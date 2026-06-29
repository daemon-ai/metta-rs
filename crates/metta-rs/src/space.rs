//! `MorkSpace`: a Hyperon [`Space`]/[`SpaceMut`] backed by a shared MORK store.
//!
//! Storage lives in MORK's `PathMap` trie ([`MorkStore`]); matching reuses
//! Hyperon's own [`match_atoms`] exactly as the reference `AtomIndex` does
//! (`match_atoms(&stored_entry, &query)`), which yields bit-for-bit parity with
//! `GroundingSpace` on the supported (symbolic + primitive-grounded) subset.

use std::borrow::Cow;
use std::cell::RefCell;
use std::collections::HashSet;
use std::fmt;
use std::rc::Rc;

use hyperon_atom::matcher::{match_atoms, BindingsSet};
use hyperon_atom::subexpr::split_expr;
use hyperon_atom::{Atom, VariableAtom};
use hyperon_common::FlexRef;
use hyperon_space::{
    complex_query, Space, SpaceCommon, SpaceEvent, SpaceMut, SpaceVisitor, COMMA_SYMBOL,
};

use crate::grounded::GroundedRegistry;
use crate::native::{self, NativeOutcome};
use crate::store::MorkStore;
use crate::{counters, join};

/// Logical Hyperon space backed by a shared MORK store and one namespace.
#[derive(Clone)]
pub struct MorkSpace {
    common: SpaceCommon,
    store: Rc<RefCell<MorkStore>>,
    namespace: u64,
}

impl MorkSpace {
    /// Create a space view over `store` for `namespace`.
    pub fn new(store: Rc<RefCell<MorkStore>>, namespace: u64) -> Self {
        Self {
            common: SpaceCommon::default(),
            store,
            namespace,
        }
    }

    /// Create a standalone space with its own fresh store (namespace 0).
    pub fn standalone() -> Self {
        Self::new(Rc::new(RefCell::new(MorkStore::new())), 0)
    }

    /// Namespace id for this logical space.
    pub fn namespace(&self) -> u64 {
        self.namespace
    }

    /// Access the shared store.
    pub fn store(&self) -> Rc<RefCell<MorkStore>> {
        Rc::clone(&self.store)
    }

    /// Snapshot the backing store's entire trie to PathMap `.paths` binary data
    /// (a fast on-disk format for grounded-free stores; see
    /// [`MorkStore::save_paths`] for the grounded-atom limitation).
    pub fn save_paths<W: std::io::Write>(&self, target: &mut W) -> crate::Result<()> {
        self.store.borrow().save_paths(target)
    }

    /// Restore a `.paths` snapshot into the backing store ([`MorkStore::load_paths`]).
    pub fn load_paths<R: std::io::Read>(&self, source: R) -> crate::Result<()> {
        self.store.borrow_mut().load_paths(source)
    }

    /// Reference conjunctive-query path: Hyperon's `complex_query` fold in the
    /// original factor order (no selectivity planner). This is the differential
    /// oracle for [`Self::native_join`] and the "RM-unordered" benchmark config,
    /// isolating the planner's ordering win from the Phase 7 matcher win.
    pub fn query_unordered(&self, query: &Atom) -> BindingsSet {
        complex_query(query, |query| self.single_query(query))
    }

    /// Native conjunctive join over `factors` (the arguments of a top-level
    /// `(, ...)`): plan a selectivity-ordered evaluation order, then run the
    /// same nested-loop/merge as `complex_query` in that order. Result-equivalent
    /// to `complex_query` (only factor order differs); see [`crate::join`].
    fn native_join(&self, factors: &[Atom]) -> BindingsSet {
        let order = {
            let store = self.store.borrow();
            join::plan_order(factors, |factor| store.candidate_count(self.namespace, factor))
        };
        let (result, max_intermediate) =
            join::run_join(factors, &order, |factor| self.single_query(factor));
        counters::record_join(max_intermediate);
        result
    }

    fn single_query(&self, query: &Atom) -> BindingsSet {
        // Native indexed query: descend the trie to the query's ground prefix,
        // then confirm indexed (ground) candidates by structural byte-unification
        // and dynamic candidates with Hyperon's matcher. Indexed candidates are
        // streamed (one reused byte buffer, no per-candidate allocation).
        let store = self.store.borrow();
        let g = store.grounded();

        let query_vars: HashSet<&VariableAtom> =
            query.iter().filter_type::<&VariableAtom>().collect();
        // A ground query binds nothing on the native (ground-candidate) path, so
        // its bindings are already empty -- narrowing is a no-op there and can be
        // skipped. The dynamic/`match_atoms` path still narrows (a stored
        // variable rule does bind, and those bindings must be dropped).
        let ground_query = query_vars.is_empty();

        let mut result = BindingsSet::empty();
        let mut candidate_count = 0u64;

        // Indexed (fully-ground) candidates: native byte-unification, with a
        // per-candidate fallback to decode + `match_atoms` if native matching
        // cannot complete soundly (or the query is not byte-encodable). Skipped
        // entirely when the namespace has no indexed atoms (an all-dynamic,
        // rule-only program like SICP): the `QueryScratch::encode` + trie descent
        // would be pure per-dispatch waste, and rule dispatch is the hot path.
        if store.has_indexed_atoms(self.namespace) {
            match crate::codec::QueryScratch::encode(query) {
                Ok(scratch) => {
                    store.for_each_indexed_match(self.namespace, query, |cand_bytes| {
                        candidate_count += 1;
                        match native::native_match(scratch.bytes(), scratch.vars(), cand_bytes, g) {
                            NativeOutcome::Matched(bindings) => {
                                crate::counters::record_native(true);
                                if ground_query {
                                    result.push(bindings);
                                } else {
                                    result.push(bindings.narrow_vars(&query_vars));
                                }
                            }
                            NativeOutcome::NoMatch => {
                                crate::counters::record_native(true);
                            }
                            NativeOutcome::Unsupported => {
                                crate::counters::record_native(false);
                                confirm_decoded(cand_bytes, query, &query_vars, g, &mut result);
                            }
                        }
                    });
                }
                Err(err) => {
                    log::debug!("MorkSpace::single_query: query not encodable ({err}); decoding indexed candidates");
                    store.for_each_indexed_match(self.namespace, query, |cand_bytes| {
                        candidate_count += 1;
                        crate::counters::record_native(false);
                        confirm_decoded(cand_bytes, query, &query_vars, g, &mut result);
                    });
                }
            }
        }

        // Dynamic candidates (stored variables or groundeds): always confirmed
        // by Hyperon's matcher on the decoded atom / live grounded value. The
        // decoded set is memoized in the store (invalidated on dynamic mutation),
        // so a join's many probes do not each re-decode the whole dynamic class.
        match store.dynamic_candidates_cached(self.namespace) {
            Ok(dynamic) => {
                // Head-index probe: a dispatch query `(= (Head args) $x)` visits only
                // its bucket (+ the catch-all of variable-headed atoms); a query with
                // a variable at the dispatch position visits every bucket (sound, no
                // pruning). This replaces the linear scan of the whole dynamic class.
                let qkey = crate::store::dispatch_hash(query);
                dynamic.for_each_candidate(qkey, |(entry, _occurrence)| {
                    candidate_count += 1;
                    counters::record_match_atoms();
                    // The cache holds variable rules with fixed (build-time) names.
                    // `match_atoms` needs the stored atom's variables fresh per query
                    // (decode used to provide this); freshen a variable-bearing entry
                    // with a cheap rename instead of re-decoding it from bytes. Var-
                    // free entries (incl. live groundeds) are matched directly.
                    let mut matched = false;
                    if atom_has_variable(entry) {
                        let fresh = freshen_vars(entry, &mut std::collections::HashMap::new());
                        for bindings in match_atoms(&fresh, query) {
                            matched = true;
                            result.push(bindings.narrow_vars(&query_vars));
                        }
                    } else {
                        for bindings in match_atoms(entry, query) {
                            matched = true;
                            result.push(bindings.narrow_vars(&query_vars));
                        }
                    }
                    counters::record_candidate_match(matched);
                });
            }
            Err(err) => log::warn!("MorkSpace::single_query: dynamic enumeration failed: {err}"),
        }

        crate::counters::record_query(candidate_count);
        result
    }
}

/// Whether `atom` contains a variable (a stored variable rule). Grounded-only or
/// purely-symbolic atoms return false and need no per-query freshening.
fn atom_has_variable(atom: &Atom) -> bool {
    match atom {
        Atom::Variable(_) => true,
        Atom::Expression(e) => e.children().iter().any(atom_has_variable),
        _ => false,
    }
}

/// Alpha-rename every variable in `atom` to a fresh unique variable (consistently
/// within the atom, via `map`). Replaces the implicit freshening that decoding a
/// stored rule from bytes used to provide, so a *cached* variable rule can be
/// `match_atoms`-ed without variable capture across queries. Groundeds keep their
/// shared `Rc` (only variables are renamed), preserving live-state semantics.
fn freshen_vars(atom: &Atom, map: &mut std::collections::HashMap<VariableAtom, VariableAtom>) -> Atom {
    match atom {
        Atom::Variable(v) => {
            let fresh = map
                .entry(v.clone())
                .or_insert_with(|| v.clone().make_unique());
            Atom::Variable(fresh.clone())
        }
        Atom::Expression(e) => {
            Atom::expr(e.children().iter().map(|c| freshen_vars(c, map)).collect::<Vec<_>>())
        }
        other => other.clone(),
    }
}

/// Decode one indexed candidate's bytes and confirm it with Hyperon's matcher,
/// pushing any bindings into `result`. Used as the native-path fallback.
fn confirm_decoded(
    cand_bytes: &[u8],
    query: &Atom,
    query_vars: &HashSet<&VariableAtom>,
    registry: &GroundedRegistry,
    result: &mut BindingsSet,
) {
    match crate::codec::decode(cand_bytes, registry) {
        Ok(atom) => {
            counters::record_match_atoms();
            for bindings in match_atoms(&atom, query) {
                result.push(bindings.narrow_vars(query_vars));
            }
        }
        Err(err) => log::warn!("MorkSpace::single_query: candidate decode failed: {err}"),
    }
}

impl Space for MorkSpace {
    fn common(&self) -> FlexRef<'_, SpaceCommon> {
        FlexRef::from_simple(&self.common)
    }

    fn query(&self, query: &Atom) -> BindingsSet {
        let _t = counters::enter(counters::Phase::Query);
        // A top-level conjunction `(, f1 f2 ...)` is run through the native join
        // planner; every other shape uses `complex_query` (which reduces to a
        // single `single_query`), preserving exact reference behavior.
        if let Some((op, args)) = split_expr(query) {
            if *op == COMMA_SYMBOL {
                let factors: Vec<Atom> = args.cloned().collect();
                return self.native_join(&factors);
            }
        }
        complex_query(query, |query| self.single_query(query))
    }

    fn atom_count(&self) -> Option<usize> {
        Some(self.store.borrow().count(self.namespace))
    }

    fn visit(&self, v: &mut dyn SpaceVisitor) -> Result<(), ()> {
        let entries = self.store.borrow().atoms_in(self.namespace).map_err(|_| ())?;
        for (atom, _occurrence) in entries {
            v.accept(Cow::Owned(atom));
        }
        Ok(())
    }

    fn as_any(&self) -> &dyn std::any::Any {
        self
    }
}

impl SpaceMut for MorkSpace {
    fn add(&mut self, atom: Atom) {
        let _t = counters::enter(counters::Phase::Load);
        match self.store.borrow_mut().add(self.namespace, &atom) {
            Ok(()) => {
                counters::record_inserts(1);
                self.common.notify_all_observers(&SpaceEvent::Add(atom));
            }
            Err(err) => log::warn!("MorkSpace::add skipped (unsupported atom): {err}"),
        }
    }

    fn remove(&mut self, atom: &Atom) -> bool {
        match self.store.borrow_mut().remove(self.namespace, atom) {
            Ok(true) => {
                self.common
                    .notify_all_observers(&SpaceEvent::Remove(atom.clone()));
                true
            }
            _ => false,
        }
    }

    fn replace(&mut self, from: &Atom, to: Atom) -> bool {
        let removed = self
            .store
            .borrow_mut()
            .remove(self.namespace, from)
            .unwrap_or(false);
        if removed {
            if let Err(err) = self.store.borrow_mut().add(self.namespace, &to) {
                log::warn!("MorkSpace::replace add failed (unsupported atom): {err}");
            }
            self.common
                .notify_all_observers(&SpaceEvent::Replace(from.clone(), to));
            true
        } else {
            false
        }
    }

    fn as_any_mut(&mut self) -> &mut dyn std::any::Any {
        self
    }
}

impl fmt::Debug for MorkSpace {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "MorkSpace-ns{} ({self:p})", self.namespace)
    }
}

impl fmt::Display for MorkSpace {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "MorkSpace-ns{}", self.namespace)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn space_tracks_namespace() {
        let space = MorkSpace::new(Rc::new(RefCell::new(MorkStore::new())), 7);
        assert_eq!(space.namespace(), 7);
    }

    #[test]
    fn add_query_symbol() {
        let mut space = MorkSpace::standalone();
        space.add(Atom::sym("A"));
        assert_eq!(space.query(&Atom::sym("A")), BindingsSet::single());
        assert_eq!(space.query(&Atom::sym("B")), BindingsSet::empty());
    }
}
