//! Shared backing store: one MORK `PathMap` trie holding every logical space.
//!
//! Atoms are stored at namespace/occurrence-tagged paths (see [`crate::namespace`]).
//! Matching is performed at the Hyperon level (see [`crate::space`]); this layer
//! owns storage, duplicate accounting, and the grounded registry.

use std::collections::HashMap;

use hyperon_atom::Atom;
use pathmap::zipper::{ZipperIteration, ZipperMoving};
use pathmap::PathMap;

use crate::codec;
use crate::error::Result;
use crate::grounded::GroundedRegistry;
use crate::namespace;

/// Shared backing store for MORK kernel state.
#[derive(Debug, Default)]
pub struct MorkStore {
    trie: PathMap<()>,
    next_occurrence: u64,
    grounded: GroundedRegistry,
    counts: HashMap<u64, usize>,
}

impl MorkStore {
    /// Create an empty store.
    pub fn new() -> Self {
        Self::default()
    }

    /// Reserve the next occurrence id used to preserve duplicate atoms.
    pub fn allocate_occurrence(&mut self) -> u64 {
        let occurrence = self.next_occurrence;
        self.next_occurrence = self.next_occurrence.saturating_add(1);
        occurrence
    }

    /// Add `atom` to `namespace`. Each call stores a fresh occurrence, so
    /// duplicates accumulate exactly like Hyperon's `GroundingSpace`.
    pub fn add(&mut self, namespace: u64, atom: &Atom) -> Result<()> {
        let encoded = codec::encode(atom, &mut self.grounded)?;
        let occurrence = self.allocate_occurrence();
        let key = namespace::key(namespace, encoded.as_bytes(), occurrence);
        self.trie.insert(key, ());
        *self.counts.entry(namespace).or_insert(0) += 1;
        Ok(())
    }

    /// Remove one occurrence of `atom` from `namespace`. Returns whether an
    /// occurrence was found and removed.
    pub fn remove(&mut self, namespace: u64, atom: &Atom) -> Result<bool> {
        let encoded = match codec::encode_lookup(atom, &self.grounded)? {
            Some(encoded) => encoded,
            // References a grounded value never stored here: cannot be present.
            None => return Ok(false),
        };
        let prefix = namespace::atom_prefix(namespace, encoded.as_bytes());

        let full_key = {
            let mut zipper = self.trie.read_zipper_at_borrowed_path(&prefix);
            if zipper.to_next_val() {
                let mut key = prefix.clone();
                key.extend_from_slice(zipper.path());
                Some(key)
            } else {
                None
            }
        };

        match full_key {
            Some(key) => {
                self.trie.remove(&key);
                if let Some(count) = self.counts.get_mut(&namespace) {
                    *count = count.saturating_sub(1);
                }
                Ok(true)
            }
            None => Ok(false),
        }
    }

    /// Decode every atom stored in `namespace` together with its occurrence id.
    pub fn atoms_in(&self, namespace: u64) -> Result<Vec<(Atom, u64)>> {
        let prefix = namespace::ns_prefix(namespace);

        let mut suffixes: Vec<Vec<u8>> = Vec::new();
        {
            let mut zipper = self.trie.read_zipper_at_borrowed_path(&prefix);
            while zipper.to_next_val() {
                suffixes.push(zipper.path().to_vec());
            }
        }

        let mut out = Vec::with_capacity(suffixes.len());
        for suffix in &suffixes {
            if let Some((encoded, occurrence)) = namespace::split_namespace_suffix(suffix) {
                let atom = codec::decode(encoded, &self.grounded)?;
                out.push((atom, occurrence));
            }
        }
        Ok(out)
    }

    /// Number of occurrences (not distinct atoms) stored in `namespace`.
    pub fn count(&self, namespace: u64) -> usize {
        self.counts.get(&namespace).copied().unwrap_or(0)
    }

    /// Total occurrences across all namespaces.
    pub fn total(&self) -> usize {
        self.counts.values().copied().sum()
    }

    /// Read-only access to the grounded registry (diagnostics/tests).
    pub fn grounded(&self) -> &GroundedRegistry {
        &self.grounded
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn occurrence_ids_are_monotonic() {
        let mut store = MorkStore::new();
        assert_eq!(store.allocate_occurrence(), 0);
        assert_eq!(store.allocate_occurrence(), 1);
    }

    #[test]
    fn duplicate_atoms_accumulate_and_remove_one_at_a_time() {
        let mut store = MorkStore::new();
        let atom = Atom::sym("A");
        store.add(0, &atom).unwrap();
        store.add(0, &atom).unwrap();
        assert_eq!(store.count(0), 2);

        assert!(store.remove(0, &atom).unwrap());
        assert_eq!(store.count(0), 1);
        assert!(store.remove(0, &atom).unwrap());
        assert_eq!(store.count(0), 0);
        assert!(!store.remove(0, &atom).unwrap());
    }

    #[test]
    fn namespaces_are_isolated() {
        let mut store = MorkStore::new();
        store.add(1, &Atom::sym("A")).unwrap();
        store.add(2, &Atom::sym("B")).unwrap();

        let ns1: Vec<_> = store.atoms_in(1).unwrap().into_iter().map(|(a, _)| a).collect();
        let ns2: Vec<_> = store.atoms_in(2).unwrap().into_iter().map(|(a, _)| a).collect();
        assert_eq!(ns1, vec![Atom::sym("A")]);
        assert_eq!(ns2, vec![Atom::sym("B")]);
    }
}
