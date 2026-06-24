//! Path layout for storing many logical Hyperon spaces in one shared MORK trie.
//!
//! Every stored atom occupies a unique path:
//!
//! ```text
//! [ namespace : 8 BE ][ class : 1 ][ encoded atom (self-delimiting) ][ occurrence : 8 BE ]
//! ```
//!
//! - the namespace prefix isolates logical spaces inside one `PathMap`;
//! - the **class** byte separates ground atoms ([`CLASS_GROUND`]) from
//!   variable-bearing atoms ([`CLASS_VAR`]). Ground atoms can be found soundly by
//!   descending the trie to a query's ground prefix; variable-bearing atoms
//!   (rules) must always be considered as match candidates, so they live in a
//!   separate subtree that is enumerated wholesale (their count is bounded by
//!   program size, not data size);
//! - the occurrence suffix preserves duplicate atoms despite `PathMap<()>` being
//!   a set of paths, and has fixed width so a stored path splits unambiguously.

/// Width in bytes of both the namespace and occurrence ids.
pub const ID_WIDTH: usize = 8;

/// Class byte for fully-ground atoms (trie-indexable by ground prefix).
pub const CLASS_GROUND: u8 = 0;
/// Class byte for atoms containing at least one variable (always a candidate).
pub const CLASS_VAR: u8 = 1;

/// Root prefix for one logical space (both classes live under it).
pub fn ns_prefix(namespace: u64) -> [u8; ID_WIDTH] {
    namespace.to_be_bytes()
}

/// Root prefix for one class within a namespace.
pub fn class_prefix(namespace: u64, class: u8) -> Vec<u8> {
    let mut prefix = Vec::with_capacity(ID_WIDTH + 1);
    prefix.extend_from_slice(&namespace.to_be_bytes());
    prefix.push(class);
    prefix
}

/// Prefix shared by all occurrences of one atom (namespace + class + encoding).
pub fn atom_prefix(namespace: u64, class: u8, encoded: &[u8]) -> Vec<u8> {
    let mut prefix = class_prefix(namespace, class);
    prefix.extend_from_slice(encoded);
    prefix
}

/// Full stored path for one occurrence of an atom.
pub fn key(namespace: u64, class: u8, encoded: &[u8], occurrence: u64) -> Vec<u8> {
    let mut k = atom_prefix(namespace, class, encoded);
    k.extend_from_slice(&occurrence.to_be_bytes());
    k
}

/// Choose the class byte for an atom based on whether it contains a variable.
pub fn class_for(has_variable: bool) -> u8 {
    if has_variable {
        CLASS_VAR
    } else {
        CLASS_GROUND
    }
}
