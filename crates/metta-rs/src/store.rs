//! Shared backing store: one MORK `PathMap` trie holding every logical space.
//!
//! Atoms are stored at namespace/class/occurrence-tagged paths (see
//! [`crate::namespace`]). Matching is performed at the Hyperon level (see
//! [`crate::space`]); this layer owns storage, the ground/variable class split
//! that powers the native indexed query, duplicate accounting, and the grounded
//! registry.

use std::collections::HashMap;

use hyperon_atom::Atom;
use pathmap::zipper::{ZipperIteration, ZipperMoving};
use pathmap::PathMap;

use crate::codec::{self, QueryPrefix};
use crate::error::Result;
use crate::grounded::GroundedRegistry;
use crate::namespace::{self, CLASS_GROUND, CLASS_VAR};

/// Shared backing store for MORK kernel state.
#[derive(Debug, Default)]
pub struct MorkStore {
    trie: PathMap<()>,
    next_occurrence: u64,
    grounded: GroundedRegistry,
    counts: HashMap<u64, usize>,
}

/// Whether `atom` contains a variable anywhere (determines its storage class).
fn contains_variable(atom: &Atom) -> bool {
    match atom {
        Atom::Variable(_) => true,
        Atom::Expression(e) => e.children().iter().any(contains_variable),
        _ => false,
    }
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
        let class = namespace::class_for(contains_variable(atom));
        let occurrence = self.allocate_occurrence();
        let key = namespace::key(namespace, class, encoded.as_bytes(), occurrence);
        self.trie.insert(key, ());
        *self.counts.entry(namespace).or_insert(0) += 1;
        Ok(())
    }

    /// Remove one occurrence of `atom` from `namespace`. Returns whether an
    /// occurrence was found and removed.
    pub fn remove(&mut self, namespace: u64, atom: &Atom) -> Result<bool> {
        let encoded = match codec::encode_lookup(atom, &self.grounded)? {
            Some(encoded) => encoded,
            None => return Ok(false),
        };
        let class = namespace::class_for(contains_variable(atom));
        let prefix = namespace::atom_prefix(namespace, class, encoded.as_bytes());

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

    /// Decode every atom stored in `namespace` (both classes) with occurrence id.
    pub fn atoms_in(&self, namespace: u64) -> Result<Vec<(Atom, u64)>> {
        let mut out = self.atoms_under(namespace, CLASS_GROUND, &[])?;
        out.extend(self.atoms_under(namespace, CLASS_VAR, &[])?);
        Ok(out)
    }

    /// Decode stored atoms of one `class` whose encoding begins with `prefix`,
    /// by descending the read zipper to `ns ++ class ++ prefix` (no full scan).
    pub fn atoms_under(&self, namespace: u64, class: u8, prefix: &[u8]) -> Result<Vec<(Atom, u64)>> {
        let mut root = namespace::class_prefix(namespace, class);
        root.extend_from_slice(prefix);

        let mut suffixes: Vec<Vec<u8>> = Vec::new();
        {
            let mut zipper = self.trie.read_zipper_at_borrowed_path(&root);
            while zipper.to_next_val() {
                suffixes.push(zipper.path().to_vec());
            }
        }

        let mut out = Vec::with_capacity(suffixes.len());
        for suffix in &suffixes {
            // `suffix` = remainder of the encoded atom ++ fixed-width occurrence.
            if suffix.len() < namespace::ID_WIDTH {
                continue;
            }
            let split = suffix.len() - namespace::ID_WIDTH;
            let occurrence = u64::from_be_bytes(suffix[split..].try_into().unwrap());
            let mut encoded = Vec::with_capacity(prefix.len() + split);
            encoded.extend_from_slice(prefix);
            encoded.extend_from_slice(&suffix[..split]);
            let atom = codec::decode(&encoded, &self.grounded)?;
            out.push((atom, occurrence));
        }
        Ok(out)
    }

    /// Sound candidate set for `query` in `namespace`:
    /// - ground atoms found by descending to the query's ground prefix, plus
    /// - every variable-bearing atom (a stored rule may unify even where the
    ///   query is ground, so all must be considered).
    ///
    /// The returned vector is a superset of true matches; callers confirm each
    /// candidate with Hyperon's matcher, preserving exact `GroundingSpace`
    /// semantics. Its length is the candidate count.
    pub fn query_candidates(&self, namespace: u64, query: &Atom) -> Result<Vec<(Atom, u64)>> {
        let mut out = match codec::encode_query_prefix(query, &self.grounded) {
            // An unregistered grounded in the prefix means no ground fact can
            // match, but variable-bearing rules still might.
            QueryPrefix::Absent => Vec::new(),
            QueryPrefix::Prefix { bytes, .. } => self.atoms_under(namespace, CLASS_GROUND, &bytes)?,
        };
        out.extend(self.atoms_under(namespace, CLASS_VAR, &[])?);
        Ok(out)
    }

    /// Candidate count for `query` (ground subtree hits + all variable atoms),
    /// used to assert that prefiltering actually prunes.
    pub fn candidate_count(&self, namespace: u64, query: &Atom) -> usize {
        let ground = match codec::encode_query_prefix(query, &self.grounded) {
            QueryPrefix::Absent => 0,
            QueryPrefix::Prefix { bytes, .. } => self.count_under(namespace, CLASS_GROUND, &bytes),
        };
        ground + self.count_under(namespace, CLASS_VAR, &[])
    }

    fn count_under(&self, namespace: u64, class: u8, prefix: &[u8]) -> usize {
        let mut root = namespace::class_prefix(namespace, class);
        root.extend_from_slice(prefix);
        let mut zipper = self.trie.read_zipper_at_borrowed_path(&root);
        let mut count = 0usize;
        while zipper.to_next_val() {
            count += 1;
        }
        count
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

    #[test]
    fn anchored_query_prunes_ground_facts_but_keeps_rules() {
        let mut store = MorkStore::new();
        // Many ground facts under one head.
        for i in 0..1000u64 {
            store
                .add(0, &Atom::expr([Atom::sym("k"), Atom::sym(format!("s{i}"))]))
                .unwrap();
        }
        // A couple of variable-bearing rules.
        store
            .add(0, &Atom::expr([Atom::sym("="), Atom::expr([Atom::sym("f"), Atom::var("x")]), Atom::var("x")]))
            .unwrap();

        // Exact-ground anchored query: must visit only a tiny candidate set.
        let query = Atom::expr([Atom::sym("k"), Atom::sym("s0")]);
        let candidates = store.candidate_count(0, &query);
        assert!(candidates < 10, "expected heavy pruning, got {candidates} candidates");

        // The matching fact is among the candidates.
        let found: Vec<_> = store.query_candidates(0, &query).unwrap();
        assert!(found.iter().any(|(a, _)| *a == query));
    }

    #[test]
    fn variable_rule_is_candidate_even_for_unregistered_grounded_query() {
        let mut store = MorkStore::new();
        store
            .add(0, &Atom::expr([Atom::sym("f"), Atom::var("x")]))
            .unwrap();
        // Query with a grounded value never stored: ground branch empty, but the
        // variable rule must still be a candidate.
        let query = Atom::expr([Atom::sym("f"), Atom::value(99i64)]);
        let candidates = store.query_candidates(0, &query).unwrap();
        assert_eq!(candidates.len(), 1);
    }
}
