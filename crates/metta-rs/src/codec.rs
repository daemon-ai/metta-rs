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

use std::cell::RefCell;

use hyperon_atom::{Atom, VariableAtom};
use mork_expr::{byte_item, item_byte, Tag};

use crate::counters;
use crate::error::{MorkError, Result};
use crate::grounded::GroundedRegistry;

thread_local! {
    /// Pool of reusable `(bytes, vars)` buffers for query encoding, so the
    /// per-`single_query` `encode_query_bytes` does not re-allocate on the hot
    /// path (one `single_query` runs per join probe -- tens of thousands at
    /// scale). Buffers are returned to the pool on [`QueryScratch`] drop.
    static QUERY_SCRATCH_POOL: RefCell<Vec<(Vec<u8>, Vec<VariableAtom>)>> =
        const { RefCell::new(Vec::new()) };
}

/// RAII-pooled scratch for encoding a query pattern to `mork_expr` bytes. Holds
/// `(bytes, vars)` borrowed from a thread-local pool; on drop the buffers are
/// cleared-on-reuse and returned, so repeated encodes reuse the same capacity.
pub struct QueryScratch {
    bytes: Vec<u8>,
    vars: Vec<VariableAtom>,
}

impl QueryScratch {
    /// Encode `query` into pooled buffers (0-based `VarRef`, as [`encode_query_bytes`]).
    pub fn encode(query: &Atom) -> Result<Self> {
        let _t = counters::enter(counters::Phase::Codec);
        let (mut bytes, mut vars) = QUERY_SCRATCH_POOL
            .with(|p| p.borrow_mut().pop())
            .unwrap_or_default();
        bytes.clear();
        vars.clear();
        let mut scratch = GroundedRegistry::new();
        match encode_query_inner(query, &mut bytes, &mut vars, &mut scratch) {
            Ok(()) => Ok(QueryScratch { bytes, vars }),
            Err(e) => {
                // Return the buffers to the pool even on failure.
                QUERY_SCRATCH_POOL.with(|p| p.borrow_mut().push((bytes, vars)));
                Err(e)
            }
        }
    }

    /// The encoded query bytes.
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    /// The query's distinct variables in encode order.
    pub fn vars(&self) -> &[VariableAtom] {
        &self.vars
    }
}

impl Drop for QueryScratch {
    fn drop(&mut self) {
        let bytes = std::mem::take(&mut self.bytes);
        let vars = std::mem::take(&mut self.vars);
        QUERY_SCRATCH_POOL.with(|p| p.borrow_mut().push((bytes, vars)));
    }
}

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
    let _t = counters::enter(counters::Phase::Codec);
    let mut out = Vec::new();
    let mut vars: Vec<VariableAtom> = Vec::new();
    encode_insert(atom, &mut out, &mut vars, registry)?;
    Ok(EncodedExpr(out))
}

/// Encode `atom` as a query pattern and return its bytes together with the
/// query's distinct variables in **encode order** (pre-order first occurrence).
///
/// Grounded atoms in the query are interned in a throwaway [`GroundedRegistry`]
/// (their per-instance sentinel ids are irrelevant: a grounded query term can
/// never match an indexed, ground candidate, so the bytes only need to be
/// well-formed). The returned variable order maps directly onto the `(0, k)`
/// keys produced by `mork_expr::unify`, so `vars[k]` is the variable bound by
/// the `k`-th `NewVar` encountered on the query side.
pub fn encode_query_bytes(atom: &Atom) -> Result<(Vec<u8>, Vec<VariableAtom>)> {
    let _t = counters::enter(counters::Phase::Codec);
    let mut out = Vec::new();
    let mut vars: Vec<VariableAtom> = Vec::new();
    let mut scratch = GroundedRegistry::new();
    encode_query_inner(atom, &mut out, &mut vars, &mut scratch)?;
    Ok((out, vars))
}

/// Encode `atom` with `mork_expr`'s 0-based `VarRef` convention into `out`,
/// sharing `vars` and `registry` with the caller. The reducer compiler uses this
/// to encode a rule's LHS and RHS with one shared `vars` (so a variable keeps a
/// consistent index across LHS/RHS) and one shared `registry` (so grounded
/// values round-trip across the seed, rules, and decoded results).
pub fn encode_zero_based_into(
    atom: &Atom,
    out: &mut Vec<u8>,
    vars: &mut Vec<VariableAtom>,
    registry: &mut GroundedRegistry,
) -> Result<()> {
    let _t = counters::enter(counters::Phase::Codec);
    encode_query_inner(atom, out, vars, registry)
}

/// Encode a query pattern using `mork_expr`'s variable convention: the `k`-th
/// distinct variable is a `NewVar`, and every repeat is `VarRef(k)` with a
/// **0-based** index. This differs from the storage codec ([`encode_insert`]),
/// which uses 1-based `VarRef`s for its own round-tripping decode. The
/// distinction matters only here, because these bytes are consumed by
/// [`mork_expr::unify`] (whose `var_opt` reads `VarRef(i)` as variable index
/// `i`), whereas stored variable-bearing atoms live in the dynamic class and are
/// only ever decoded by [`decode`], never unified.
fn encode_query_inner(
    atom: &Atom,
    out: &mut Vec<u8>,
    vars: &mut Vec<VariableAtom>,
    registry: &mut GroundedRegistry,
) -> Result<()> {
    match atom {
        Atom::Symbol(s) => write_symbol(out, s.name().as_bytes()),
        Atom::Variable(v) => {
            if let Some(pos) = vars.iter().position(|x| x == v) {
                out.push(item_byte(Tag::VarRef(pos as u8)));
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
        Atom::Grounded(_) => {
            // Dedupe: equal grounded values must share an id so they encode to
            // identical bytes for the kernel's byte-level joins/matches.
            let id = registry.intern_dedup(atom);
            write_grounded(out, id);
            Ok(())
        }
        Atom::Expression(e) => {
            let children = e.children();
            write_arity(out, children.len())?;
            for child in children {
                encode_query_inner(child, out, vars, registry)?;
            }
            Ok(())
        }
    }
}

/// Encode `atom` for lookup only (no registration). Returns `Ok(None)` when the
/// atom references a grounded value that was never stored, which means no stored
/// path can match it.
pub fn encode_lookup(atom: &Atom, registry: &GroundedRegistry) -> Result<Option<EncodedExpr>> {
    let _t = counters::enter(counters::Phase::Codec);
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
    let _t = counters::enter(counters::Phase::Codec);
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
        // A grounded atom occurrence cannot be located by bytes (each occurrence
        // has a distinct identity). Atoms containing groundeds are removed via the
        // dynamic-class equality scan in `MorkStore::remove`, so this path is only
        // reached for grounded-free atoms in practice.
        Atom::Grounded(_) => {
            let _ = registry;
            Ok(false)
        }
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
/// subtree of indexable atoms that can possibly match.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct QueryPrefix {
    /// Bytes to descend the indexed subtree by.
    pub bytes: Vec<u8>,
    /// True when the query has no variables/groundeds, so `bytes` is the complete
    /// encoding (an exact lookup).
    pub fully_ground: bool,
}

/// Extract the contiguous ground byte-prefix of `atom`: the bytes before its
/// first "wildcard" position (a variable, a grounded atom, or an oversize term).
/// The result is a sound byte-prefix of every *indexable* stored atom that can
/// match `atom`, so descending the indexed subtree to it never drops a true
/// match. Atoms with variables/groundeds live in the always-candidate class and
/// are matched separately, so a grounded in the query is treated as a wildcard.
pub fn encode_query_prefix(atom: &Atom, _registry: &GroundedRegistry) -> QueryPrefix {
    let _t = counters::enter(counters::Phase::Codec);
    let mut out = Vec::new();
    let mut stopped = false;
    build_prefix(atom, &mut out, &mut stopped);
    QueryPrefix {
        bytes: out,
        fully_ground: !stopped,
    }
}

/// Append ground bytes until the first wildcard position (variable, grounded, or
/// oversize term), at which point `stopped` is set and no further bytes are
/// written.
fn build_prefix(atom: &Atom, out: &mut Vec<u8>, stopped: &mut bool) {
    if *stopped {
        return;
    }
    match atom {
        Atom::Variable(_) | Atom::Grounded(_) => {
            *stopped = true;
        }
        Atom::Symbol(s) => {
            let bytes = s.name().as_bytes();
            if bytes.is_empty() || bytes.len() > MAX_TAG_VALUE {
                *stopped = true; // not byte-representable: treat as a wildcard
                return;
            }
            out.push(item_byte(Tag::SymbolSize(bytes.len() as u8)));
            out.extend_from_slice(bytes);
        }
        Atom::Expression(e) => {
            let children = e.children();
            if children.len() > MAX_TAG_VALUE {
                *stopped = true;
                return;
            }
            out.push(item_byte(Tag::Arity(children.len() as u8)));
            for child in children {
                if *stopped {
                    break;
                }
                build_prefix(child, out, stopped);
            }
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
        let prefix = encode_query_prefix(&atom, &reg);
        assert!(prefix.fully_ground);
        assert_eq!(prefix.bytes, full.as_bytes());
    }

    #[test]
    fn anchored_prefix_stops_at_first_variable() {
        let reg = GroundedRegistry::new();
        // (edge a $x): prefix is the encoding of the ground head "(edge a" part.
        let query = Atom::expr([Atom::sym("edge"), Atom::sym("a"), Atom::var("x")]);
        let mut expected = Vec::new();
        expected.push(item_byte(Tag::Arity(3)));
        expected.push(item_byte(Tag::SymbolSize(4)));
        expected.extend_from_slice(b"edge");
        expected.push(item_byte(Tag::SymbolSize(1)));
        expected.extend_from_slice(b"a");

        let prefix = encode_query_prefix(&query, &reg);
        assert!(!prefix.fully_ground);
        assert_eq!(prefix.bytes, expected);
    }

    #[test]
    fn variable_first_prefix_is_arity_only() {
        let reg = GroundedRegistry::new();
        let query = Atom::expr([Atom::var("p"), Atom::sym("a"), Atom::sym("b")]);
        let prefix = encode_query_prefix(&query, &reg);
        assert!(!prefix.fully_ground);
        assert_eq!(prefix.bytes, vec![item_byte(Tag::Arity(3))]);
    }

    #[test]
    fn bare_variable_prefix_is_empty() {
        let reg = GroundedRegistry::new();
        let prefix = encode_query_prefix(&Atom::var("x"), &reg);
        assert!(!prefix.fully_ground);
        assert!(prefix.bytes.is_empty());
    }

    #[test]
    fn grounded_in_query_is_a_wildcard_not_absent() {
        let reg = GroundedRegistry::new();
        // A grounded atom stops the prefix (treated as a wildcard); the matching
        // stored atoms live in the always-candidate class.
        let prefix = encode_query_prefix(&Atom::value(7i64), &reg);
        assert!(!prefix.fully_ground);
        assert!(prefix.bytes.is_empty());

        // (foo 42): prefix is "(foo", stopping at the grounded argument.
        let query = Atom::expr([Atom::sym("foo"), Atom::value(42i64)]);
        let mut expected = Vec::new();
        expected.push(item_byte(Tag::Arity(2)));
        expected.push(item_byte(Tag::SymbolSize(3)));
        expected.extend_from_slice(b"foo");
        let prefix = encode_query_prefix(&query, &reg);
        assert!(!prefix.fully_ground);
        assert_eq!(prefix.bytes, expected);
    }
}

