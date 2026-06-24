//! Path layout for storing many logical Hyperon spaces in one shared MORK trie.
//!
//! Every stored atom occupies a unique path:
//!
//! ```text
//! [ namespace : LEB128 ][ class : 1 ][ encoded atom (self-delimiting) ][ occurrence : 8 BE ]
//! ```
//!
//! - the namespace prefix isolates logical spaces inside one `PathMap`. It is
//!   LEB128-encoded, which is *prefix-free* (a complete LEB128 value is never a
//!   strict prefix of another), so descending the trie by a namespace prefix
//!   stays sound while small namespaces cost ~1 byte instead of 8;
//! - the **class** byte separates indexable atoms ([`CLASS_INDEXED`]) from
//!   dynamic atoms ([`CLASS_DYNAMIC`]). Indexable atoms contain no variables and
//!   no grounded atoms, so they can be found soundly by descending the trie to a
//!   query's ground prefix. Dynamic atoms (those with variables or grounded
//!   atoms) cannot be soundly byte-prefiltered -- a stored rule's variable, or a
//!   grounded atom's live/custom match, may match where the bytes differ -- so
//!   they live in a separate subtree that is always enumerated as candidates
//!   (their count is bounded by program size, not data size);
//! - the occurrence suffix preserves duplicate atoms despite `PathMap<()>` being
//!   a set of paths, and has fixed width so a stored path splits unambiguously
//!   into `(encoded_atom, occurrence)` by taking the trailing [`ID_WIDTH`] bytes.

/// Width in bytes of the fixed-width occurrence suffix.
pub const ID_WIDTH: usize = 8;

/// Class byte for indexable atoms (no variables, no groundeds): byte-prefix
/// searchable.
pub const CLASS_INDEXED: u8 = 0;
/// Class byte for dynamic atoms (containing a variable or a grounded atom):
/// always a match candidate, never byte-prefiltered.
pub const CLASS_DYNAMIC: u8 = 1;

/// Append the unsigned LEB128 encoding of `value` to `out`.
fn push_leb128(mut value: u64, out: &mut Vec<u8>) {
    loop {
        let mut byte = (value & 0x7f) as u8;
        value >>= 7;
        if value != 0 {
            byte |= 0x80;
        }
        out.push(byte);
        if value == 0 {
            break;
        }
    }
}

/// Root prefix for one logical space (both classes live under it).
pub fn ns_prefix(namespace: u64) -> Vec<u8> {
    let mut prefix = Vec::new();
    push_leb128(namespace, &mut prefix);
    prefix
}

/// Root prefix for one class within a namespace.
pub fn class_prefix(namespace: u64, class: u8) -> Vec<u8> {
    let mut prefix = ns_prefix(namespace);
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

/// Choose the class byte for an atom: dynamic if it contains a variable or a
/// grounded atom, otherwise indexable.
pub fn class_for(is_dynamic: bool) -> u8 {
    if is_dynamic {
        CLASS_DYNAMIC
    } else {
        CLASS_INDEXED
    }
}
