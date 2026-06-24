//! Path layout for storing many logical Hyperon spaces in one shared MORK trie.
//!
//! Every stored atom occupies a unique path:
//!
//! ```text
//! [ namespace : 8 BE bytes ][ encoded atom (self-delimiting) ][ occurrence : 8 BE bytes ]
//! ```
//!
//! - the namespace prefix isolates logical spaces inside one `PathMap`;
//! - the occurrence suffix preserves duplicate atoms despite `PathMap<()>` being
//!   a set of paths (equal atoms differ only in their occurrence id);
//! - the occurrence suffix has fixed width, so a path read back under a namespace
//!   splits unambiguously into `(encoded_atom, occurrence)`.

/// Width in bytes of both the namespace and occurrence ids.
pub const ID_WIDTH: usize = 8;

/// Namespace prefix (the read-zipper root for enumerating one logical space).
pub fn ns_prefix(namespace: u64) -> [u8; ID_WIDTH] {
    namespace.to_be_bytes()
}

/// Prefix shared by all occurrences of one atom within a namespace.
pub fn atom_prefix(namespace: u64, encoded: &[u8]) -> Vec<u8> {
    let mut prefix = Vec::with_capacity(ID_WIDTH + encoded.len());
    prefix.extend_from_slice(&namespace.to_be_bytes());
    prefix.extend_from_slice(encoded);
    prefix
}

/// Full stored path for one occurrence of an atom.
pub fn key(namespace: u64, encoded: &[u8], occurrence: u64) -> Vec<u8> {
    let mut k = atom_prefix(namespace, encoded);
    k.extend_from_slice(&occurrence.to_be_bytes());
    k
}

/// Split a path read *under a namespace zipper* (i.e. the bytes after the
/// namespace prefix) into the encoded atom and its occurrence id.
pub fn split_namespace_suffix(suffix: &[u8]) -> Option<(&[u8], u64)> {
    if suffix.len() < ID_WIDTH {
        return None;
    }
    let split = suffix.len() - ID_WIDTH;
    let (encoded, occ_bytes) = suffix.split_at(split);
    let occ = u64::from_be_bytes(occ_bytes.try_into().ok()?);
    Some((encoded, occ))
}

/// Split a path read *under an atom-prefix zipper* (the bytes after the
/// namespace + encoded atom) into just the occurrence id.
pub fn occurrence_from_suffix(suffix: &[u8]) -> Option<u64> {
    if suffix.len() != ID_WIDTH {
        return None;
    }
    u64::from_be_bytes(suffix.try_into().ok()?).into()
}
