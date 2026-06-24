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
use hyperon_atom::{Atom, VariableAtom};
use hyperon_common::FlexRef;
use hyperon_space::{complex_query, Space, SpaceCommon, SpaceEvent, SpaceMut, SpaceVisitor};

use crate::store::MorkStore;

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

    fn single_query(&self, query: &Atom) -> BindingsSet {
        // Native indexed query: descend the trie to the query's ground prefix
        // and confirm only the candidate subtree with Hyperon's matcher.
        let entries = match self.store.borrow().query_candidates(self.namespace, query) {
            Ok(entries) => entries,
            Err(err) => {
                log::warn!("MorkSpace::single_query: enumeration failed: {err}");
                return BindingsSet::empty();
            }
        };

        crate::counters::record_query(entries.len() as u64);

        let query_vars: HashSet<&VariableAtom> =
            query.iter().filter_type::<&VariableAtom>().collect();

        let mut result = BindingsSet::empty();
        for (entry, _occurrence) in &entries {
            for bindings in match_atoms(entry, query) {
                result.push(bindings.narrow_vars(&query_vars));
            }
        }
        result
    }
}

impl Space for MorkSpace {
    fn common(&self) -> FlexRef<'_, SpaceCommon> {
        FlexRef::from_simple(&self.common)
    }

    fn query(&self, query: &Atom) -> BindingsSet {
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
        match self.store.borrow_mut().add(self.namespace, &atom) {
            Ok(()) => self.common.notify_all_observers(&SpaceEvent::Add(atom)),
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
