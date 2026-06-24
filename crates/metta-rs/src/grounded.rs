//! Registry that gives every grounded atom a stable adapter-owned identity.
//!
//! MORK's path encoding only stores symbols, variables, and expression arities.
//! Grounded atoms (numbers, strings, custom values) are therefore interned here:
//! the codec emits a small sentinel "symbol" carrying the registry id, and the
//! original [`Atom`] is recovered by cloning the registered entry. Interning is
//! deduplicated by [`PartialEq`], so equal grounded atoms encode to identical
//! bytes (required for exact-path removal and duplicate accounting).

use hyperon_atom::Atom;

/// Maps grounded atoms to stable u32 ids and back.
#[derive(Debug, Default, Clone)]
pub struct GroundedRegistry {
    entries: Vec<Atom>,
}

impl GroundedRegistry {
    pub fn new() -> Self {
        Self::default()
    }

    /// Return the id for `atom`, registering it if it is not already known.
    /// Deduplicates by structural equality so equal grounded atoms share an id.
    pub fn intern(&mut self, atom: &Atom) -> u32 {
        if let Some(id) = self.lookup(atom) {
            return id;
        }
        let id = self.entries.len() as u32;
        self.entries.push(atom.clone());
        id
    }

    /// Return the id for `atom` if it has already been registered.
    pub fn lookup(&self, atom: &Atom) -> Option<u32> {
        self.entries.iter().position(|e| e == atom).map(|i| i as u32)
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
