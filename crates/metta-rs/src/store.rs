//! Shared backing store: one MORK `PathMap` trie holding every logical space.
//!
//! Atoms are stored at namespace/class/occurrence-tagged paths (see
//! [`crate::namespace`]). Matching is performed at the Hyperon level (see
//! [`crate::space`]); this layer owns storage, the indexed/dynamic class split
//! that powers the native indexed query, duplicate accounting, and the grounded
//! registry.

use std::cell::RefCell;
use std::collections::HashMap;
use std::rc::Rc;

use hyperon_atom::Atom;
use pathmap::zipper::{ZipperIteration, ZipperMoving};
use pathmap::PathMap;

use crate::codec;
use crate::error::Result;
use crate::grounded::GroundedRegistry;
use crate::namespace::{self, CLASS_DYNAMIC, CLASS_INDEXED};

/// Shared backing store for MORK kernel state.
#[derive(Debug, Default)]
pub struct MorkStore {
    trie: PathMap<()>,
    next_occurrence: u64,
    grounded: GroundedRegistry,
    counts: HashMap<u64, usize>,
    /// Per-namespace memoized decode of the dynamic class (variable rules and
    /// grounded-bearing atoms), which `single_query` must scan on every call
    /// (dynamic atoms cannot be byte-pruned). Rebuilt lazily and invalidated on
    /// any dynamic add/remove, so a read-heavy KB (or a join issuing many probes)
    /// decodes the dynamic set once instead of once per query. Interior `RefCell`
    /// lets it refresh under the shared borrow `single_query` holds.
    dynamic_cache: RefCell<HashMap<u64, Rc<Vec<(Atom, u64)>>>>,
}

/// Whether `atom` is "dynamic": contains a variable or a grounded atom. Dynamic
/// atoms cannot be soundly byte-prefiltered (a stored variable may unify where
/// bytes differ; a grounded atom matches by its live/custom logic), so they go
/// to the always-candidate class.
fn is_dynamic(atom: &Atom) -> bool {
    match atom {
        Atom::Variable(_) | Atom::Grounded(_) => true,
        Atom::Expression(e) => e.children().iter().any(is_dynamic),
        Atom::Symbol(_) => false,
    }
}

/// Whether `atom` contains a grounded atom anywhere (its byte encoding is then
/// per-instance and cannot be used to locate it for removal).
fn contains_grounded(atom: &Atom) -> bool {
    match atom {
        Atom::Grounded(_) => true,
        Atom::Expression(e) => e.children().iter().any(contains_grounded),
        _ => false,
    }
}

/// Whether `atom` contains a variable anywhere. A variable-bearing stored atom
/// must be re-decoded (re-freshened) on every query, so it disqualifies the
/// dynamic-candidate cache for its namespace.
fn has_variable(atom: &Atom) -> bool {
    match atom {
        Atom::Variable(_) => true,
        Atom::Expression(e) => e.children().iter().any(has_variable),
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
        let dynamic = is_dynamic(atom);
        let encoded = codec::encode(atom, &mut self.grounded)?;
        let class = namespace::class_for(dynamic);
        let occurrence = self.allocate_occurrence();
        let key = namespace::key(namespace, class, encoded.as_bytes(), occurrence);
        self.trie.insert(key, ());
        *self.counts.entry(namespace).or_insert(0) += 1;
        if dynamic {
            self.invalidate_dynamic_cache(namespace);
        }
        Ok(())
    }

    /// Drop the memoized dynamic-candidate set for `namespace` (it changed).
    fn invalidate_dynamic_cache(&mut self, namespace: u64) {
        self.dynamic_cache.borrow_mut().remove(&namespace);
    }

    /// Remove one occurrence of `atom` from `namespace`. Returns whether an
    /// occurrence was found and removed.
    pub fn remove(&mut self, namespace: u64, atom: &Atom) -> Result<bool> {
        // Any dynamic removal changes the memoized dynamic set; invalidate up
        // front (over-invalidation only forces a lazy rebuild and is harmless).
        if is_dynamic(atom) {
            self.invalidate_dynamic_cache(namespace);
        }

        // Grounded atoms encode per-instance, so they can't be byte-located;
        // scan the dynamic class and match by Hyperon equality (live value).
        if contains_grounded(atom) {
            return self.remove_dynamic_by_equality(namespace, atom);
        }

        // Grounded-free atoms (indexed, or variable-only rules) encode
        // deterministically and can be located by their byte prefix.
        let encoded = match codec::encode_lookup(atom, &self.grounded)? {
            Some(encoded) => encoded,
            None => return Ok(false),
        };
        let class = namespace::class_for(is_dynamic(atom));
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
                self.decrement(namespace);
                Ok(true)
            }
            None => Ok(false),
        }
    }

    fn remove_dynamic_by_equality(&mut self, namespace: u64, atom: &Atom) -> Result<bool> {
        let root = namespace::class_prefix(namespace, CLASS_DYNAMIC);

        let hit = {
            let mut found = None;
            let mut zipper = self.trie.read_zipper_at_borrowed_path(&root);
            while zipper.to_next_val() {
                let suffix = zipper.path();
                if suffix.len() < namespace::ID_WIDTH {
                    continue;
                }
                let split = suffix.len() - namespace::ID_WIDTH;
                let decoded = codec::decode(&suffix[..split], &self.grounded)?;
                if decoded == *atom {
                    let mut key = root.clone();
                    key.extend_from_slice(suffix);
                    found = Some(key);
                    break;
                }
            }
            found
        };

        match hit {
            Some(key) => {
                self.trie.remove(&key);
                self.decrement(namespace);
                Ok(true)
            }
            None => Ok(false),
        }
    }

    fn decrement(&mut self, namespace: u64) {
        if let Some(count) = self.counts.get_mut(&namespace) {
            *count = count.saturating_sub(1);
        }
    }

    /// Decode every atom stored in `namespace` (both classes) with occurrence id.
    pub fn atoms_in(&self, namespace: u64) -> Result<Vec<(Atom, u64)>> {
        let mut out = self.atoms_under(namespace, CLASS_INDEXED, &[])?;
        out.extend(self.atoms_under(namespace, CLASS_DYNAMIC, &[])?);
        Ok(out)
    }

    /// Decode stored atoms of one `class` whose encoding begins with `prefix`,
    /// by descending the read zipper to `ns ++ class ++ prefix` (no full scan).
    ///
    /// Decodes inline within the zipper walk, reusing a single `encoded` scratch
    /// buffer across candidates (the read zipper borrows `self.trie` and `decode`
    /// borrows `self.grounded` -- disjoint shared borrows), so there is no
    /// per-candidate `Vec` churn beyond the decoded atom itself.
    pub fn atoms_under(&self, namespace: u64, class: u8, prefix: &[u8]) -> Result<Vec<(Atom, u64)>> {
        let mut root = namespace::class_prefix(namespace, class);
        root.extend_from_slice(prefix);

        let mut out: Vec<(Atom, u64)> = Vec::new();
        let mut encoded: Vec<u8> = Vec::new();
        let mut zipper = self.trie.read_zipper_at_borrowed_path(&root);
        while zipper.to_next_val() {
            let suffix = zipper.path();
            // `suffix` = remainder of the encoded atom ++ fixed-width occurrence.
            if suffix.len() < namespace::ID_WIDTH {
                continue;
            }
            let split = suffix.len() - namespace::ID_WIDTH;
            let occurrence = u64::from_be_bytes(suffix[split..].try_into().unwrap());
            encoded.clear();
            encoded.extend_from_slice(prefix);
            encoded.extend_from_slice(&suffix[..split]);
            let atom = codec::decode(&encoded, &self.grounded)?;
            out.push((atom, occurrence));
        }
        Ok(out)
    }

    /// Sound candidate set for `query` in `namespace`:
    /// - indexed atoms found by descending to the query's ground prefix, plus
    /// - every dynamic atom (a variable rule may unify, or a grounded atom may
    ///   match by its live value, even where the bytes differ).
    ///
    /// The returned vector is a superset of true matches; callers confirm each
    /// candidate with Hyperon's matcher, preserving exact `GroundingSpace`
    /// semantics. Its length is the candidate count.
    pub fn query_candidates(&self, namespace: u64, query: &Atom) -> Result<Vec<(Atom, u64)>> {
        let prefix = codec::encode_query_prefix(query, &self.grounded);
        let mut out = self.atoms_under(namespace, CLASS_INDEXED, &prefix.bytes)?;
        out.extend(self.atoms_under(namespace, CLASS_DYNAMIC, &[])?);
        Ok(out)
    }

    /// Like [`Self::query_candidates`], but split by class for native matching:
    /// indexed candidates are returned as their **raw encoded atom bytes** (the
    /// occurrence suffix stripped), so the caller can unify them structurally
    /// without a full decode; dynamic candidates are returned **decoded** (with
    /// occurrence id) for `match_atoms`.
    pub fn query_candidates_split(
        &self,
        namespace: u64,
        query: &Atom,
    ) -> Result<(Vec<Vec<u8>>, Vec<(Atom, u64)>)> {
        let prefix = codec::encode_query_prefix(query, &self.grounded);
        let indexed = self.indexed_candidate_bytes(namespace, &prefix.bytes);
        let dynamic = self.atoms_under(namespace, CLASS_DYNAMIC, &[])?;
        Ok((indexed, dynamic))
    }

    /// Stream the raw encoded bytes of each indexed candidate for `query` to `f`,
    /// reusing a single scratch buffer (no `Vec<Vec<u8>>`, no per-candidate
    /// allocation). The bytes passed to `f` are valid only for that call. This is
    /// the allocation-lean path used by [`crate::space::MorkSpace::single_query`].
    pub fn for_each_indexed_candidate(&self, namespace: u64, query: &Atom, mut f: impl FnMut(&[u8])) {
        let prefix = codec::encode_query_prefix(query, &self.grounded);
        let mut root = namespace::class_prefix(namespace, CLASS_INDEXED);
        root.extend_from_slice(&prefix.bytes);

        let mut encoded: Vec<u8> = Vec::new();
        let mut zipper = self.trie.read_zipper_at_borrowed_path(&root);
        while zipper.to_next_val() {
            let suffix = zipper.path();
            if suffix.len() < namespace::ID_WIDTH {
                continue;
            }
            let split = suffix.len() - namespace::ID_WIDTH;
            encoded.clear();
            encoded.extend_from_slice(&prefix.bytes);
            encoded.extend_from_slice(&suffix[..split]);
            f(&encoded);
        }
    }

    /// Every dynamic-class atom in `namespace`, decoded (with occurrence id), for
    /// `match_atoms` confirmation. (A variable rule may unify, or a grounded atom
    /// may match by its live value, even where the bytes differ.)
    pub fn dynamic_candidates(&self, namespace: u64) -> Result<Vec<(Atom, u64)>> {
        self.atoms_under(namespace, CLASS_DYNAMIC, &[])
    }

    /// Memoized [`Self::dynamic_candidates`]: returns a shared `Rc` to the decoded
    /// dynamic set for `namespace`, so a join (many probes) or a read-heavy KB
    /// pays the decode once, not once per query.
    ///
    /// Soundness -- two constraints:
    /// - **Variable freshening.** [`codec::decode`] alpha-renames each stored
    ///   variable to a globally-unique instance *per call*, exactly as
    ///   `GroundingSpace` re-renames stored atoms on every query; reusing a
    ///   decoded variable-bearing atom across queries would share variable
    ///   instances and cause capture. So the cache is used **only when the
    ///   dynamic class is entirely variable-free** (e.g. grounded-valued KB
    ///   facts -- the regime this targets). A namespace holding any
    ///   variable-bearing dynamic atom (a stored `(= (f $x) ..)` rule) falls back
    ///   to a fresh decode every call, preserving per-query freshening.
    /// - **Live groundeds.** A cached var-free atom may carry a mutable grounded
    ///   (`State`); the decoded atom shares the grounded `Rc`, so an in-place
    ///   `change-state!` is reflected, and add/remove (the only structural
    ///   changes) invalidate the entry.
    pub fn dynamic_candidates_cached(&self, namespace: u64) -> Result<Rc<Vec<(Atom, u64)>>> {
        if let Some(cached) = self.dynamic_cache.borrow().get(&namespace) {
            return Ok(Rc::clone(cached));
        }
        let built = self.atoms_under(namespace, CLASS_DYNAMIC, &[])?;
        let cacheable = !built.iter().any(|(atom, _)| has_variable(atom));
        let built = Rc::new(built);
        if cacheable {
            self.dynamic_cache
                .borrow_mut()
                .insert(namespace, Rc::clone(&built));
        }
        Ok(built)
    }

    /// Raw encoded atom bytes (no decode, occurrence suffix stripped) of indexed
    /// atoms whose encoding begins with `prefix`.
    fn indexed_candidate_bytes(&self, namespace: u64, prefix: &[u8]) -> Vec<Vec<u8>> {
        let mut root = namespace::class_prefix(namespace, CLASS_INDEXED);
        root.extend_from_slice(prefix);

        let mut out: Vec<Vec<u8>> = Vec::new();
        let mut zipper = self.trie.read_zipper_at_borrowed_path(&root);
        while zipper.to_next_val() {
            let suffix = zipper.path();
            if suffix.len() < namespace::ID_WIDTH {
                continue;
            }
            let split = suffix.len() - namespace::ID_WIDTH;
            let mut encoded = Vec::with_capacity(prefix.len() + split);
            encoded.extend_from_slice(prefix);
            encoded.extend_from_slice(&suffix[..split]);
            out.push(encoded);
        }
        out
    }

    /// Candidate count for `query` (indexed-subtree hits + all dynamic atoms),
    /// used to assert that prefiltering actually prunes.
    pub fn candidate_count(&self, namespace: u64, query: &Atom) -> usize {
        let prefix = codec::encode_query_prefix(query, &self.grounded);
        self.count_under(namespace, CLASS_INDEXED, &prefix.bytes)
            + self.count_under(namespace, CLASS_DYNAMIC, &[])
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
    use std::cell::RefCell;
    use std::rc::Rc;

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
    fn anchored_query_prunes_indexed_facts_but_keeps_dynamic() {
        let mut store = MorkStore::new();
        for i in 0..1000u64 {
            store
                .add(0, &Atom::expr([Atom::sym("k"), Atom::sym(format!("s{i}"))]))
                .unwrap();
        }
        store
            .add(0, &Atom::expr([Atom::sym("="), Atom::expr([Atom::sym("f"), Atom::var("x")]), Atom::var("x")]))
            .unwrap();

        let query = Atom::expr([Atom::sym("k"), Atom::sym("s0")]);
        let candidates = store.candidate_count(0, &query);
        assert!(candidates < 10, "expected heavy pruning, got {candidates} candidates");

        let found: Vec<_> = store.query_candidates(0, &query).unwrap();
        assert!(found.iter().any(|(a, _)| *a == query));
    }

    #[test]
    fn variable_rule_is_candidate_for_grounded_query() {
        let mut store = MorkStore::new();
        store.add(0, &Atom::expr([Atom::sym("f"), Atom::var("x")])).unwrap();
        // Query with a grounded value: the ground branch is empty, but the
        // variable rule must still be a candidate.
        let query = Atom::expr([Atom::sym("f"), Atom::value(99i64)]);
        let candidates = store.query_candidates(0, &query).unwrap();
        assert_eq!(candidates.len(), 1);
    }

    #[test]
    fn grounded_atoms_have_independent_identity() {
        let mut store = MorkStore::new();
        // Two equal-by-value but independent mutable groundeds.
        let a = Rc::new(RefCell::new(1i64));
        let b = Rc::new(RefCell::new(1i64));
        store.add(0, &Atom::expr([Atom::sym("s"), Atom::value(a.clone())])).unwrap();
        store.add(0, &Atom::expr([Atom::sym("s"), Atom::value(b.clone())])).unwrap();
        assert_eq!(store.count(0), 2, "equal groundeds must not be deduped");

        // Mutate one instance; the registered clone shares its Rc.
        *a.borrow_mut() = 99;

        let mut vals: Vec<i64> = store
            .atoms_in(0)
            .unwrap()
            .into_iter()
            .filter_map(|(atom, _)| match atom {
                Atom::Expression(e) => e
                    .children()
                    .get(1)
                    .and_then(|c| c.as_gnd::<Rc<RefCell<i64>>>())
                    .map(|r| *r.borrow()),
                _ => None,
            })
            .collect();
        vals.sort();
        assert_eq!(vals, vec![1, 99], "mutating one grounded must not affect the other");
    }

    #[test]
    fn removes_grounded_containing_atom_by_equality() {
        let mut store = MorkStore::new();
        let atom = Atom::expr([Atom::sym("n"), Atom::value(7i64)]);
        store.add(0, &atom).unwrap();
        store.add(0, &atom).unwrap();
        assert_eq!(store.count(0), 2);

        assert!(store.remove(0, &atom).unwrap());
        assert_eq!(store.count(0), 1);
        assert!(store.remove(0, &atom).unwrap());
        assert_eq!(store.count(0), 0);
        assert!(!store.remove(0, &atom).unwrap());
    }
}
