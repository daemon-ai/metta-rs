//! Structural, binary codec between Hyperon [`Atom`]s and MORK's compact path
//! encoding (`mork_expr` tags).
//!
//! Layout (one tag byte each, six payload bits):
//! - `Arity(n)`     expression with `n` children (`n < 64`)
//! - `SymbolSize(s)` symbol of `s` bytes follows (`1 <= s < 64`)
//! - `NewVar`       first occurrence of a variable
//! - `VarRef(i)`    repeat of the `i`-th variable (1-based, `i < 64`)
//!
//! Grounded atoms are interned in a [`GroundedRegistry`] and emitted as a
//! 5-byte sentinel symbol `[0xFF, id_le_0..4]`. `0xFF` is never a valid UTF-8
//! byte, so it can never collide with a real symbol name.

use hyperon_atom::{Atom, VariableAtom};
use mork_expr::{byte_item, item_byte, Tag};

use crate::error::{MorkError, Result};
use crate::grounded::GroundedRegistry;

/// Maximum value representable in a compact tag payload.
pub const MAX_TAG_VALUE: usize = 63;

const GROUNDED_SENTINEL: u8 = 0xFF;
const GROUNDED_SYMBOL_LEN: usize = 5; // sentinel byte + u32 id

/// Owned encoded expression (a MORK path payload).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct EncodedExpr(Vec<u8>);

impl EncodedExpr {
    pub fn from_bytes(bytes: Vec<u8>) -> Self {
        Self(bytes)
    }

    pub fn as_bytes(&self) -> &[u8] {
        &self.0
    }

    pub fn into_bytes(self) -> Vec<u8> {
        self.0
    }
}

/// Encode `atom`, registering any grounded atoms in `registry`.
pub fn encode(atom: &Atom, registry: &mut GroundedRegistry) -> Result<EncodedExpr> {
    let mut out = Vec::new();
    let mut vars: Vec<VariableAtom> = Vec::new();
    encode_insert(atom, &mut out, &mut vars, registry)?;
    Ok(EncodedExpr(out))
}

/// Encode `atom` for lookup only (no registration). Returns `Ok(None)` when the
/// atom references a grounded value that was never stored, which means no stored
/// path can match it.
pub fn encode_lookup(atom: &Atom, registry: &GroundedRegistry) -> Result<Option<EncodedExpr>> {
    let mut out = Vec::new();
    let mut vars: Vec<VariableAtom> = Vec::new();
    if encode_lookup_inner(atom, &mut out, &mut vars, registry)? {
        Ok(Some(EncodedExpr(out)))
    } else {
        Ok(None)
    }
}

/// Decode bytes produced by [`encode`] back into an [`Atom`]. Variables are
/// regenerated with deterministic fresh names, so the result is identical to the
/// original up to alpha-renaming.
pub fn decode(bytes: &[u8], registry: &GroundedRegistry) -> Result<Atom> {
    let mut pos = 0usize;
    let mut vars: Vec<VariableAtom> = Vec::new();
    let atom = decode_inner(bytes, &mut pos, &mut vars, registry)?;
    if pos != bytes.len() {
        return Err(MorkError::codec("trailing bytes after decoded atom"));
    }
    Ok(atom)
}

fn write_symbol(out: &mut Vec<u8>, bytes: &[u8]) -> Result<()> {
    let len = bytes.len();
    if len == 0 {
        return Err(MorkError::unsupported("empty symbol name"));
    }
    if len > MAX_TAG_VALUE {
        return Err(MorkError::unsupported(format!(
            "symbol of {len} bytes exceeds MORK limit of {MAX_TAG_VALUE}"
        )));
    }
    out.push(item_byte(Tag::SymbolSize(len as u8)));
    out.extend_from_slice(bytes);
    Ok(())
}

fn write_grounded(out: &mut Vec<u8>, id: u32) {
    out.push(item_byte(Tag::SymbolSize(GROUNDED_SYMBOL_LEN as u8)));
    out.push(GROUNDED_SENTINEL);
    out.extend_from_slice(&id.to_le_bytes());
}

fn write_variable(out: &mut Vec<u8>, vars: &mut Vec<VariableAtom>, v: &VariableAtom) -> Result<()> {
    if let Some(pos) = vars.iter().position(|x| x == v) {
        out.push(item_byte(Tag::VarRef((pos + 1) as u8)));
    } else {
        if vars.len() >= MAX_TAG_VALUE {
            return Err(MorkError::unsupported(format!(
                "more than {MAX_TAG_VALUE} distinct variables"
            )));
        }
        vars.push(v.clone());
        out.push(item_byte(Tag::NewVar));
    }
    Ok(())
}

fn write_arity(out: &mut Vec<u8>, n: usize) -> Result<()> {
    if n > MAX_TAG_VALUE {
        return Err(MorkError::unsupported(format!(
            "expression arity {n} exceeds MORK limit of {MAX_TAG_VALUE}"
        )));
    }
    out.push(item_byte(Tag::Arity(n as u8)));
    Ok(())
}

fn encode_insert(
    atom: &Atom,
    out: &mut Vec<u8>,
    vars: &mut Vec<VariableAtom>,
    registry: &mut GroundedRegistry,
) -> Result<()> {
    match atom {
        Atom::Symbol(s) => write_symbol(out, s.name().as_bytes()),
        Atom::Variable(v) => write_variable(out, vars, v),
        Atom::Grounded(_) => {
            let id = registry.intern(atom);
            write_grounded(out, id);
            Ok(())
        }
        Atom::Expression(e) => {
            let children = e.children();
            write_arity(out, children.len())?;
            for child in children {
                encode_insert(child, out, vars, registry)?;
            }
            Ok(())
        }
    }
}

/// Returns `Ok(false)` if the atom can never match a stored path (an
/// unregistered grounded atom), short-circuiting the remaining encode.
fn encode_lookup_inner(
    atom: &Atom,
    out: &mut Vec<u8>,
    vars: &mut Vec<VariableAtom>,
    registry: &GroundedRegistry,
) -> Result<bool> {
    match atom {
        Atom::Symbol(s) => {
            write_symbol(out, s.name().as_bytes())?;
            Ok(true)
        }
        Atom::Variable(v) => {
            write_variable(out, vars, v)?;
            Ok(true)
        }
        Atom::Grounded(_) => match registry.lookup(atom) {
            Some(id) => {
                write_grounded(out, id);
                Ok(true)
            }
            None => Ok(false),
        },
        Atom::Expression(e) => {
            let children = e.children();
            write_arity(out, children.len())?;
            for child in children {
                if !encode_lookup_inner(child, out, vars, registry)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
    }
}

fn decode_inner(
    bytes: &[u8],
    pos: &mut usize,
    vars: &mut Vec<VariableAtom>,
    registry: &GroundedRegistry,
) -> Result<Atom> {
    let tag_byte = *bytes
        .get(*pos)
        .ok_or_else(|| MorkError::codec("unexpected end of encoded atom"))?;
    *pos += 1;
    match byte_item(tag_byte) {
        Tag::NewVar => {
            // Freshen every decoded stored variable with a globally-unique id,
            // exactly as GroundingSpace alpha-renames stored atoms on query.
            // Without this, distinct decoded atoms (and repeated uses of the same
            // stored rule across reduction steps) would share variable instances
            // (`v0`, id 0), causing variable capture and lost reductions.
            let v = VariableAtom::new(format!("v{}", vars.len())).make_unique();
            vars.push(v.clone());
            Ok(Atom::Variable(v))
        }
        Tag::VarRef(i) => {
            let idx = (i as usize)
                .checked_sub(1)
                .ok_or_else(|| MorkError::codec("VarRef(0) is invalid"))?;
            vars.get(idx)
                .cloned()
                .map(Atom::Variable)
                .ok_or_else(|| MorkError::codec("VarRef out of range"))
        }
        Tag::SymbolSize(s) => {
            let len = s as usize;
            let end = *pos + len;
            let data = bytes
                .get(*pos..end)
                .ok_or_else(|| MorkError::codec("symbol bytes out of range"))?;
            *pos = end;
            if len == GROUNDED_SYMBOL_LEN && data[0] == GROUNDED_SENTINEL {
                let id = u32::from_le_bytes([data[1], data[2], data[3], data[4]]);
                registry
                    .get(id)
                    .cloned()
                    .ok_or_else(|| MorkError::codec("unknown grounded id"))
            } else {
                let name = std::str::from_utf8(data)
                    .map_err(|_| MorkError::codec("symbol is not valid UTF-8"))?;
                Ok(Atom::sym(name))
            }
        }
        Tag::Arity(n) => {
            let mut children = Vec::with_capacity(n as usize);
            for _ in 0..n {
                children.push(decode_inner(bytes, pos, vars, registry)?);
            }
            Ok(Atom::expr(children))
        }
    }
}

/// The ground byte-prefix of a query, used to descend the MORK trie to the
/// subtree containing all atoms that can possibly match.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum QueryPrefix {
    /// Descend the trie by `bytes`. `fully_ground` is true when the query has no
    /// variables, so `bytes` is the complete encoding (an exact lookup).
    Prefix { bytes: Vec<u8>, fully_ground: bool },
    /// The query references a grounded atom or oversize term that was never
    /// stored, so nothing can match: the caller should return no results.
    Absent,
}

/// Extract the contiguous ground byte-prefix of `atom` (the bytes before its
/// first variable). The result is a sound byte-prefix of every stored atom that
/// can match `atom`, so descending the trie to it never drops a true match.
pub fn encode_query_prefix(atom: &Atom, registry: &GroundedRegistry) -> QueryPrefix {
    let mut out = Vec::new();
    let mut stopped = false;
    if build_prefix(atom, &mut out, &mut stopped, registry) {
        QueryPrefix::Absent
    } else {
        QueryPrefix::Prefix {
            bytes: out,
            fully_ground: !stopped,
        }
    }
}

/// Returns `true` if the (sub)atom proves the query can match nothing (an
/// unregistered grounded or an oversize term). Stops writing at the first
/// variable via `stopped`.
fn build_prefix(
    atom: &Atom,
    out: &mut Vec<u8>,
    stopped: &mut bool,
    registry: &GroundedRegistry,
) -> bool {
    if *stopped {
        return false;
    }
    match atom {
        Atom::Variable(_) => {
            *stopped = true;
            false
        }
        Atom::Symbol(s) => {
            let bytes = s.name().as_bytes();
            if bytes.is_empty() || bytes.len() > MAX_TAG_VALUE {
                return true; // cannot have been stored, so nothing matches
            }
            out.push(item_byte(Tag::SymbolSize(bytes.len() as u8)));
            out.extend_from_slice(bytes);
            false
        }
        Atom::Grounded(_) => match registry.lookup(atom) {
            Some(id) => {
                write_grounded(out, id);
                false
            }
            None => true, // grounded value never stored here
        },
        Atom::Expression(e) => {
            let children = e.children();
            if children.len() > MAX_TAG_VALUE {
                return true;
            }
            out.push(item_byte(Tag::Arity(children.len() as u8)));
            for child in children {
                if *stopped {
                    break;
                }
                if build_prefix(child, out, stopped, registry) {
                    return true;
                }
            }
            false
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exact_ground_prefix_is_full_encoding() {
        let mut reg = GroundedRegistry::new();
        let atom = Atom::expr([Atom::sym("k"), Atom::sym("s0")]);
        let full = encode(&atom, &mut reg).unwrap();
        match encode_query_prefix(&atom, &reg) {
            QueryPrefix::Prefix { bytes, fully_ground } => {
                assert!(fully_ground);
                assert_eq!(bytes, full.as_bytes());
            }
            QueryPrefix::Absent => panic!("ground atom must not be Absent"),
        }
    }

    #[test]
    fn anchored_prefix_stops_at_first_variable() {
        let mut reg = GroundedRegistry::new();
        // (edge a $x): prefix is the encoding of the ground head "(edge a" part.
        let query = Atom::expr([Atom::sym("edge"), Atom::sym("a"), Atom::var("x")]);
        let expected_prefix = {
            let mut out = Vec::new();
            out.push(item_byte(Tag::Arity(3)));
            out.push(item_byte(Tag::SymbolSize(4)));
            out.extend_from_slice(b"edge");
            out.push(item_byte(Tag::SymbolSize(1)));
            out.extend_from_slice(b"a");
            out
        };
        match encode_query_prefix(&query, &reg) {
            QueryPrefix::Prefix { bytes, fully_ground } => {
                assert!(!fully_ground);
                assert_eq!(bytes, expected_prefix);
            }
            QueryPrefix::Absent => panic!("should produce a prefix"),
        }
    }

    #[test]
    fn variable_first_prefix_is_arity_only() {
        let reg = GroundedRegistry::new();
        let query = Atom::expr([Atom::var("p"), Atom::sym("a"), Atom::sym("b")]);
        match encode_query_prefix(&query, &reg) {
            QueryPrefix::Prefix { bytes, fully_ground } => {
                assert!(!fully_ground);
                assert_eq!(bytes, vec![item_byte(Tag::Arity(3))]);
            }
            QueryPrefix::Absent => panic!("should produce a prefix"),
        }
    }

    #[test]
    fn bare_variable_prefix_is_empty() {
        let reg = GroundedRegistry::new();
        match encode_query_prefix(&Atom::var("x"), &reg) {
            QueryPrefix::Prefix { bytes, fully_ground } => {
                assert!(!fully_ground);
                assert!(bytes.is_empty());
            }
            QueryPrefix::Absent => panic!("bare variable matches everything"),
        }
    }

    #[test]
    fn unregistered_grounded_is_absent() {
        let reg = GroundedRegistry::new();
        assert_eq!(encode_query_prefix(&Atom::value(7i64), &reg), QueryPrefix::Absent);
    }
}

