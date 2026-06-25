//! Registry that gives every grounded atom **occurrence** a distinct
//! adapter-owned identity.
//!
//! MORK's path encoding only stores symbols, variables, and expression arities.
//! Grounded atoms (numbers, strings, mutable `State`, custom values) are interned
//! here: the codec emits a small sentinel "symbol" carrying the registry id, and
//! the original [`Atom`] is recovered by cloning the registered entry.
//!
//! Interning does **not** deduplicate. Each `add` of a grounded atom gets a fresh
//! id, preserving per-instance identity. This matters for mutable groundeds such
//! as MeTTa's `State` (`Rc<RefCell<..>>`): two States that are equal-by-value at
//! insert time are still independent objects, and a later `change-state!` on one
//! must not appear to change the other. (A `State` clone shares its own `Rc`, so
//! the registry clone tracks that one instance's live mutation.) Atoms containing
//! grounded values are stored in the always-candidate class (see
//! [`crate::store`]), so the byte encoding of a grounded is never used to prune a
//! query -- matching is always confirmed by Hyperon's matcher on the live value.

use hyperon_atom::Atom;

/// Maps grounded-atom occurrences to distinct u32 ids and back.
#[derive(Debug, Default, Clone)]
pub struct GroundedRegistry {
    entries: Vec<Atom>,
}

impl GroundedRegistry {
    pub fn new() -> Self {
        Self::default()
    }

    /// Register `atom` and return a fresh id. Never deduplicates: distinct adds
    /// of equal-by-value groundeds get distinct identities.
    pub fn intern(&mut self, atom: &Atom) -> u32 {
        crate::counters::record_intern();
        let id = self.entries.len() as u32;
        self.entries.push(atom.clone());
        id
    }

    /// Register `atom`, reusing an existing equal-by-value entry's id if present.
    ///
    /// Used by the reducer/query encoder ([`crate::codec::encode_zero_based_into`]),
    /// where equal grounded values (numbers, pure ops, the same `&self` space)
    /// must encode to **identical bytes** so the kernel's byte-level joins and
    /// matches treat them as equal -- e.g. the same op literal appearing in two
    /// factors of one rule. The store encoder keeps the non-deduping [`Self::intern`]
    /// to preserve per-occurrence identity of mutable groundeds (`State`), which
    /// the reducer never mutates in-MORK (those ops deopt).
    pub fn intern_dedup(&mut self, atom: &Atom) -> u32 {
        if let Some(pos) = self.entries.iter().position(|e| e == atom) {
            return pos as u32;
        }
        self.intern(atom)
    }

    /// Recover the grounded atom registered under `id`.
    pub fn get(&self, id: u32) -> Option<&Atom> {
        self.entries.get(id as usize)
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }
}
