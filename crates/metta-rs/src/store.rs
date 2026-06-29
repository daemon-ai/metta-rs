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
use mork_expr::{byte_item, item_byte, Tag};
use pathmap::zipper::{ZipperIteration, ZipperMoving};
use pathmap::PathMap;

use crate::codec::{self, MAX_TAG_VALUE};
use crate::error::{MorkError, Result};
use crate::grounded::GroundedRegistry;
use crate::namespace::{self, CLASS_DYNAMIC, CLASS_INDEXED};

/// One position of a query pattern for the structural indexed-trie walk: either
/// exact bytes that must be descended (a ground symbol's `SymbolSize`+name or an
/// expression's `Arity` tag), or a wildcard that matches exactly one complete
/// stored sub-expression (a variable or grounded atom in the query).
enum MatchItem {
    Exact(Vec<u8>),
    Wildcard,
}

/// Flatten `query` into a pre-order sequence of [`MatchItem`]s. Concatenated
/// (with wildcards expanded to one term each) this is the query's `mork_expr`
/// encoding; the ground tags drive exact trie descent and the wildcards mark the
/// variable/grounded positions. A non-byte-representable symbol/arity becomes a
/// wildcard (a safe over-approximation -- `native_match` rejects false matches).
fn flatten_query(query: &Atom, items: &mut Vec<MatchItem>) {
    match query {
        Atom::Symbol(s) => {
            let name = s.name().as_bytes();
            if name.is_empty() || name.len() > MAX_TAG_VALUE {
                items.push(MatchItem::Wildcard);
            } else {
                let mut bytes = Vec::with_capacity(name.len() + 1);
                bytes.push(item_byte(Tag::SymbolSize(name.len() as u8)));
                bytes.extend_from_slice(name);
                items.push(MatchItem::Exact(bytes));
            }
        }
        Atom::Variable(_) | Atom::Grounded(_) => items.push(MatchItem::Wildcard),
        Atom::Expression(e) => {
            let children = e.children();
            if children.len() > MAX_TAG_VALUE {
                items.push(MatchItem::Wildcard);
            } else {
                items.push(MatchItem::Exact(vec![item_byte(Tag::Arity(children.len() as u8))]));
                for child in children {
                    flatten_query(child, items);
                }
            }
        }
    }
}

/// Structurally match a query pattern against the indexed trie, pruning on every
/// ground position. The zipper is rooted at `ns ++ class`; `pending_bytes` /
/// `pending_terms` track an in-progress wildcard expansion (descend any
/// `pending_bytes` bytes, then consume `pending_terms` complete sub-expressions);
/// `items` is the remaining query pattern. On consuming the full pattern, the
/// focus sits at the end of a stored atom's encoding, and each value below it is
/// one occurrence (a duplicate) -- so `f` is invoked once per occurrence with the
/// matched atom's encoded bytes. Indexed atoms are fully ground, so only
/// `Arity`/`SymbolSize` tags are ever seen.
fn match_pattern<Z: ZipperMoving>(
    z: &mut Z,
    pending_bytes: usize,
    pending_terms: usize,
    items: &[MatchItem],
    f: &mut dyn FnMut(&[u8]),
) {
    if pending_bytes > 0 {
        // Descend any one existing byte (a symbol-name byte), recurse, backtrack.
        let mask = z.child_mask();
        for b in mask.iter() {
            z.descend_to_byte(b);
            match_pattern(z, pending_bytes - 1, pending_terms, items, f);
            z.ascend(1);
        }
        return;
    }
    if pending_terms > 0 {
        // Consume one complete stored term: read its tag, branch on its shape.
        let mask = z.child_mask();
        for b in mask.iter() {
            z.descend_to_byte(b);
            match byte_item(b) {
                // An expression: its `n` children become terms still to consume.
                Tag::Arity(n) => {
                    match_pattern(z, 0, pending_terms - 1 + n as usize, items, f)
                }
                // A symbol: descend its `s` name bytes, then it is one term done.
                Tag::SymbolSize(s) => {
                    match_pattern(z, s as usize, pending_terms - 1, items, f)
                }
                // Variables/groundeds never occur in the indexed class.
                Tag::NewVar | Tag::VarRef(_) => {}
            }
            z.ascend(1);
        }
        return;
    }
    match items.first() {
        None => {
            // Full pattern matched: the focus is at the end of the atom encoding;
            // every value below is one stored occurrence of this atom.
            let atom = z.path().to_vec();
            let occurrences = z.val_count();
            for _ in 0..occurrences {
                f(&atom);
            }
        }
        Some(MatchItem::Exact(bytes)) => {
            let descended = z.descend_to_existing(bytes);
            if descended == bytes.len() {
                match_pattern(z, 0, 0, &items[1..], f);
            }
            z.ascend(descended);
        }
        Some(MatchItem::Wildcard) => {
            match_pattern(z, 0, 1, &items[1..], f);
        }
    }
}

/// Shared backing store for MORK kernel state.
#[derive(Debug, Default)]
pub struct MorkStore {
    trie: PathMap<()>,
    next_occurrence: u64,
    grounded: GroundedRegistry,
    counts: HashMap<u64, usize>,
    /// Per-namespace memoized, **head-indexed** decode of the dynamic class
    /// (variable rules and grounded-bearing atoms), which `single_query` must scan
    /// on every call (dynamic atoms cannot be byte-pruned). Rebuilt lazily and
    /// invalidated on any dynamic add/remove, so a read-heavy KB (or a join issuing
    /// many probes) decodes the dynamic set once instead of once per query. Interior
    /// `RefCell` lets it refresh under the shared borrow `single_query` holds.
    dynamic_cache: RefCell<HashMap<u64, Rc<DynamicIndex>>>,
    /// Monotonic mutation epoch: bumped on every `add`/`remove` (any namespace,
    /// any atom class). A reader that cached a result derived from the space can
    /// compare a stored epoch against the current one to detect *any* intervening
    /// mutation -- the foundation for safe cross-bang memoization and incremental
    /// maintenance under a mutable KB (§14.13). Coarse (global), used by opaque
    /// bangs whose read-set is unknown; the finer `rel_epoch` is preferred when the
    /// read relations are known.
    epoch: u64,
    /// Per-relation mutation epoch, keyed by `(namespace, head-symbol)`: bumped on
    /// every `add`/`remove` for the *mutated atom's head* (alongside the global
    /// `epoch`). A cache that read relation `H` compares `rel_epoch[(ns, H)]`, so a
    /// mutation to an *unrelated* relation does not invalidate it (sound: a query
    /// over head `H` is affected only by mutations to atoms with head `H`). A
    /// headless atom bumps only the global epoch.
    rel_epoch: HashMap<(u64, String), u64>,
}

/// Head-indexed decoded dynamic class for one namespace. Candidates are bucketed
/// by a shallow *dispatch key* -- a hash of the top head symbol and the first
/// argument's head symbol (e.g. `(=, fib)` for a `(= (fib $n) ..)` rule) -- with a
/// `catch_all` for atoms whose dispatch position is a variable/grounded (no ground
/// key). Rule dispatch (`(= (Head args) $x)`) then probes one small bucket instead
/// of linearly scanning every variable rule -- the cost that made rule-dispatch-
/// heavy programs (SICP, fizzbuzz) slower on MorkSpace than on GroundingSpace.
#[derive(Debug)]
pub struct DynamicIndex {
    by_key: HashMap<u64, Vec<(Atom, u64)>>,
    catch_all: Vec<(Atom, u64)>,
}

impl DynamicIndex {
    /// Visit the candidates a query with dispatch key `key` must consider: the
    /// matching bucket (or, for a non-shallow-ground query with `key == None`,
    /// every bucket) plus the always-considered `catch_all`. Sound: a candidate is
    /// only bucketed away from `catch_all` when its dispatch position is a ground
    /// symbol, which a ground query at that position must equal to match.
    pub fn for_each_candidate(&self, key: Option<u64>, mut f: impl FnMut(&(Atom, u64))) {
        match key {
            Some(k) => {
                if let Some(bucket) = self.by_key.get(&k) {
                    bucket.iter().for_each(&mut f);
                }
            }
            None => {
                for bucket in self.by_key.values() {
                    bucket.iter().for_each(&mut f);
                }
            }
        }
        self.catch_all.iter().for_each(&mut f);
    }
}

/// Max depth the dispatch key descends the leftmost spine of the first argument
/// looking for a ground discriminator symbol. A small bound keeps the key cheap
/// and guards against a pathologically deep left-spine; real programs find their
/// discriminator within the first level or two.
const SPINE_DEPTH: usize = 8;

/// The first ground symbol on `atom`'s *leftmost spine*: `atom` itself if it is a
/// symbol, else its first child's leftmost symbol, recursing through leading
/// expressions up to [`SPINE_DEPTH`]. `None` if the spine hits a variable or
/// grounded atom (no ground discriminator) or an empty/too-deep expression.
///
/// This is what lets the index distinguish a higher-order rule whose argument is
/// itself an application -- `(= ((lambda1 $v $b) $val) ..)`, leftmost `lambda1`
/// -- from a first-order one -- `(= (sqr $x) ..)`, leftmost `sqr`. The previous
/// one-level probe gave up (returned `None`) the moment the first argument's head
/// was an expression, dumping every such atom into the always-scanned `catch_all`
/// (the dominant wasted-scan cost on SICP/functors; see §14.16).
fn leftmost_symbol(atom: &Atom) -> Option<&str> {
    let mut cur = atom;
    for _ in 0..SPINE_DEPTH {
        match cur {
            Atom::Symbol(s) => return Some(s.name()),
            Atom::Expression(e) => cur = e.children().first()?,
            _ => return None,
        }
    }
    None
}

/// Dispatch key for `atom`: a hash of its top head symbol and the first ground
/// symbol on its first argument's leftmost spine ([`leftmost_symbol`]), or `None`
/// if either is not a ground symbol (so the atom -- as a candidate -- must live in
/// `catch_all`, and -- as a query -- must scan every bucket).
///
/// Soundness of the leftmost-spine descent: if two atoms unify, the element-0 at
/// each spine level must agree (a symbol unifies only with the equal symbol; a
/// symbol never unifies with an expression), so two unifying atoms share the same
/// leftmost symbol -- unless one hits a variable on the spine, in which case its
/// key is `None` (query: scans every bucket; candidate: lives in `catch_all`,
/// always visited). Hence the key never prunes a real match. Collisions (e.g. a
/// depth-1 `(a ..)` vs a depth-2 `((a ..) ..)`, both keyed `a`) only reduce
/// pruning; the matcher still filters, so the key need not be perfect.
pub(crate) fn dispatch_hash(atom: &Atom) -> Option<u64> {
    use std::hash::{Hash, Hasher};
    let Atom::Expression(e) = atom else { return None };
    let cs = e.children();
    if cs.len() < 2 {
        return None;
    }
    let Atom::Symbol(s0) = &cs[0] else { return None };
    let s1 = leftmost_symbol(&cs[1])?;
    let mut h = std::collections::hash_map::DefaultHasher::new();
    s0.name().hash(&mut h);
    0xffu8.hash(&mut h);
    s1.hash(&mut h);
    Some(h.finish())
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

/// The relation head of `atom` for per-relation epoch keying: the leading symbol
/// of an expression (`(edge a b)` -> `edge`), or the symbol itself for a bare
/// symbol atom. `None` for a headless atom (variable/grounded-headed expression,
/// variable, or grounded), which cannot match a head-keyed query.
fn head_symbol(atom: &Atom) -> Option<&str> {
    match atom {
        Atom::Symbol(s) => Some(s.name()),
        Atom::Expression(e) => match e.children().first() {
            Some(Atom::Symbol(s)) => Some(s.name()),
            _ => None,
        },
        _ => None,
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

impl MorkStore {
    /// Create an empty store.
    pub fn new() -> Self {
        Self::default()
    }

    /// The current mutation epoch (see the `epoch` field). Read by cache holders
    /// to detect any intervening space mutation.
    pub fn epoch(&self) -> u64 {
        self.epoch
    }

    /// The per-relation mutation epoch for `(namespace, head)` (0 if never
    /// mutated). A cache that read only relation `head` may reuse while this is
    /// unchanged, ignoring mutations to other relations.
    pub fn rel_epoch(&self, namespace: u64, head: &str) -> u64 {
        self.rel_epoch
            .get(&(namespace, head.to_string()))
            .copied()
            .unwrap_or(0)
    }

    /// Bump the global epoch and, for the mutated atom's relation head, the
    /// per-relation epoch. A headless atom (no leading symbol) bumps only the
    /// global epoch (it cannot match any head-keyed query).
    fn bump_epoch(&mut self, namespace: u64, atom: &Atom) {
        self.epoch = self.epoch.wrapping_add(1);
        if let Some(head) = head_symbol(atom) {
            let e = self.rel_epoch.entry((namespace, head.to_string())).or_insert(0);
            *e = e.wrapping_add(1);
        }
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
        self.bump_epoch(namespace, atom);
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
        // A removal attempt bumps the epoch (over-invalidation on a no-op removal
        // only forces a recompute and is sound) and, for a dynamic atom,
        // invalidates the memoized dynamic set.
        self.bump_epoch(namespace, atom);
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

    /// Whether the store holds any grounded atom (number/string/`State`/...). The
    /// binary `.paths` snapshot ([`Self::save_paths`]) only round-trips when this
    /// is `false`, because the trie stores a grounded atom's registry *id*, not
    /// its value.
    pub fn has_grounded(&self) -> bool {
        !self.grounded.is_empty()
    }

    /// Serialize the entire backing trie (all namespaces) to PathMap `.paths`
    /// binary data -- a fast, faithful snapshot for **grounded-free** stores.
    ///
    /// Errors ([`MorkError::Persistence`]) if the store holds any grounded atom:
    /// the trie stores only a grounded atom's registry *id* while its value lives
    /// in the in-memory [`GroundedRegistry`], so the bytes alone do not round-trip.
    /// Use the s-expr space dump (see the `metta-rs-runner` crate) for stores that
    /// contain grounded atoms.
    pub fn save_paths<W: std::io::Write>(&self, target: &mut W) -> Result<()> {
        if self.has_grounded() {
            return Err(MorkError::persistence(
                "store has grounded atoms (numbers/strings/state); the binary .paths \
                 format stores only their registry ids -- use the s-expr space dump",
            ));
        }
        pathmap::paths_serialization::serialize_paths(self.trie.read_zipper(), target)
            .map_err(|e| MorkError::persistence(e.to_string()))?;
        Ok(())
    }

    /// Graft a PathMap `.paths` snapshot (from [`Self::save_paths`]) into this
    /// store's trie, then advance `next_occurrence` past the maximum restored
    /// occurrence so a later [`Self::add`] cannot collide with a restored path.
    /// Intended for a fresh (empty) store; grafting into a non-empty trie unions
    /// the path sets.
    pub fn load_paths<R: std::io::Read>(&mut self, source: R) -> Result<()> {
        pathmap::paths_serialization::deserialize_paths(self.trie.write_zipper(), source, ())
            .map_err(|e| MorkError::persistence(e.to_string()))?;
        let mut max_occ: u64 = 0;
        let mut seen = false;
        let mut zipper = self.trie.read_zipper();
        while zipper.to_next_val() {
            let path = zipper.path();
            if path.len() >= namespace::ID_WIDTH {
                let occ = u64::from_be_bytes(
                    path[path.len() - namespace::ID_WIDTH..].try_into().unwrap(),
                );
                max_occ = max_occ.max(occ);
                seen = true;
            }
        }
        drop(zipper);
        self.next_occurrence = if seen { max_occ.wrapping_add(1) } else { 0 };
        self.epoch = self.epoch.wrapping_add(1);
        self.dynamic_cache.borrow_mut().clear();
        Ok(())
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

    /// Structurally enumerate indexed candidates for `query`, pruning on **every**
    /// ground sub-term (not just the leading prefix): descend exact bytes where the
    /// query is ground and branch over one complete sub-expression at each
    /// variable/grounded position. So a query like
    /// `(EVALUATION (PREDICATE $p) (CONCEPT snake))` prunes on `snake` instead of
    /// scanning every `(EVALUATION (PREDICATE *) ...)` fact. The yielded set is a
    /// sound superset of true matches (repeated-variable consistency and exactness
    /// are still confirmed by `native_match`), with per-occurrence multiplicity.
    pub fn for_each_indexed_match(&self, namespace: u64, query: &Atom, mut f: impl FnMut(&[u8])) {
        let mut items = Vec::new();
        flatten_query(query, &mut items);
        let root = namespace::class_prefix(namespace, CLASS_INDEXED);
        let mut zipper = self.trie.read_zipper_at_borrowed_path(&root);
        match_pattern(&mut zipper, 0, 0, &items, &mut f);
    }

    /// Stream the raw encoded bytes of each indexed candidate for `query` to `f`,
    /// reusing a single scratch buffer (no `Vec<Vec<u8>>`, no per-candidate
    /// allocation). The bytes passed to `f` are valid only for that call. This is
    /// the allocation-lean leading-prefix path (superseded for general patterns
    /// by [`Self::for_each_indexed_match`], kept for fully-ground/lookup use).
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
    pub fn dynamic_candidates_cached(&self, namespace: u64) -> Result<Rc<DynamicIndex>> {
        if let Some(cached) = self.dynamic_cache.borrow().get(&namespace) {
            return Ok(Rc::clone(cached));
        }
        // Decode the dynamic class once and head-index it. Caching is now
        // unconditional, *including* variable-bearing rules (`(= (f $x) ..)`):
        // previously a single variable rule disabled the cache, so every
        // rule-dispatch query re-decoded the whole dynamic class from bytes -- the
        // dominant cost on rule-dispatch-heavy programs (e.g. SICP: ~2M
        // `match_atoms`). Decode freshens variables with `make_unique`, so to
        // preserve per-query freshening the caller ([`crate::space::single_query`])
        // freshens each cached variable-bearing atom before `match_atoms` (a cheap
        // rename, not a byte-decode). Var-free atoms (incl. live groundeds) are
        // matched directly; mutations invalidate the cache, so a shared grounded
        // `Rc` stays live. The head-index buckets candidates by dispatch key so a
        // dispatch query probes one bucket instead of the whole dynamic class.
        let atoms = self.atoms_under(namespace, CLASS_DYNAMIC, &[])?;
        let mut index = DynamicIndex {
            by_key: HashMap::new(),
            catch_all: Vec::new(),
        };
        for (atom, occ) in atoms {
            match dispatch_hash(&atom) {
                Some(k) => index.by_key.entry(k).or_default().push((atom, occ)),
                None => index.catch_all.push((atom, occ)),
            }
        }
        let index = Rc::new(index);
        self.dynamic_cache
            .borrow_mut()
            .insert(namespace, Rc::clone(&index));
        Ok(index)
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

    /// Cheap existence check: does `namespace` hold any indexed (fully-ground)
    /// atoms? Lets [`crate::space::single_query`] skip the indexed-candidate path
    /// -- and its per-query `QueryScratch::encode` -- entirely for all-dynamic
    /// namespaces (rule-only programs like SICP, where every `(= (head $vars)
    /// body)` is dynamic, so the indexed class is empty and the encode + trie
    /// descent are pure per-dispatch waste). One `to_next_val`, not a full count.
    pub fn has_indexed_atoms(&self, namespace: u64) -> bool {
        let root = namespace::class_prefix(namespace, CLASS_INDEXED);
        let mut zipper = self.trie.read_zipper_at_borrowed_path(&root);
        zipper.to_next_val()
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

    // --- dispatch key: leftmost-spine descent (P4, §14.16) ---

    fn lhs_rule(arg1: Atom) -> Atom {
        Atom::expr([Atom::sym("="), arg1, Atom::var("x")])
    }

    #[test]
    fn leftmost_spine_descends_through_expression_argument() {
        // A first-order rule `(= (sqr $x) ..)` and a higher-order rule
        // `(= ((lambda1 $v $b) $val) ..)` must land in *different* buckets: the
        // one-level probe used to give up on the latter (expr-headed arg1) and
        // dump it into `catch_all`, scanned by every `(sqr ..)` dispatch.
        let sqr = lhs_rule(Atom::expr([Atom::sym("sqr"), Atom::var("x")]));
        let lam = lhs_rule(Atom::expr([
            Atom::expr([Atom::sym("lambda1"), Atom::var("v"), Atom::var("b")]),
            Atom::var("val"),
        ]));
        let ksqr = dispatch_hash(&sqr);
        let klam = dispatch_hash(&lam);
        assert!(ksqr.is_some(), "first-order rule must be keyed");
        assert!(klam.is_some(), "higher-order (expr-arg1) rule must now be keyed, not catch_all");
        assert_ne!(ksqr, klam, "sqr and lambda1 rules must occupy distinct buckets");
    }

    #[test]
    fn leftmost_spine_query_matches_its_bucket() {
        // A concrete lambda application keys to the same bucket as the rule.
        let rule = lhs_rule(Atom::expr([
            Atom::expr([Atom::sym("lambda1"), Atom::var("v"), Atom::var("b")]),
            Atom::var("val"),
        ]));
        let query = Atom::expr([
            Atom::sym("="),
            Atom::expr([
                Atom::expr([Atom::sym("lambda1"), Atom::sym("V"), Atom::sym("B")]),
                Atom::sym("Z"),
            ]),
            Atom::var("x"),
        ]);
        assert_eq!(dispatch_hash(&rule), dispatch_hash(&query));
    }

    #[test]
    fn leftmost_spine_stops_at_variable_head() {
        // A genuinely unkeyable arg1 (variable at the spine, e.g. the stack idiom
        // `(= ($s (put $x)) ..)`) still has no key -> stays in catch_all (sound).
        let stack = lhs_rule(Atom::expr([
            Atom::var("s"),
            Atom::expr([Atom::sym("put"), Atom::var("x")]),
        ]));
        assert_eq!(dispatch_hash(&stack), None);
    }

    #[test]
    fn expr_arg1_atoms_no_longer_pollute_catch_all() {
        // `(probability ((Name Likes Act) p))` facts (expr-headed arg1) must be
        // bucketed away from an unrelated `=`-dispatch query, which previously
        // scanned all of them in catch_all (functors.query, §14.16).
        let mut store = MorkStore::new();
        for i in 0..50u64 {
            store
                .add(
                    0,
                    &Atom::expr([
                        Atom::sym("probability"),
                        Atom::expr([
                            Atom::expr([Atom::sym(format!("N{i}")), Atom::sym("Likes"), Atom::sym("Act")]),
                            Atom::value(i as i64),
                        ]),
                    ]),
                )
                .unwrap();
        }
        // A variable rule the `=`-dispatch genuinely wants.
        store.add(0, &lhs_rule(Atom::expr([Atom::sym("sqr"), Atom::var("y")]))).unwrap();

        let index = store.dynamic_candidates_cached(0).unwrap();
        // The probability facts are bucketed (not catch_all): catch_all should
        // hold none of them.
        assert!(
            index.catch_all.iter().all(|(a, _)| match a {
                Atom::Expression(e) => !matches!(e.children().first(), Some(Atom::Symbol(s)) if s.name() == "probability"),
                _ => true,
            }),
            "probability facts must not sit in the always-scanned catch_all"
        );

        // An `=`-dispatch query visits its small bucket, never the 50 facts.
        let qkey = dispatch_hash(&Atom::expr([
            Atom::sym("="),
            Atom::expr([Atom::sym("sqr"), Atom::value(5i64)]),
            Atom::var("z"),
        ]));
        let mut visited = 0usize;
        index.for_each_candidate(qkey, |_| visited += 1);
        assert!(visited < 5, "expected the `=`-dispatch to skip the 50 probability facts, visited {visited}");
    }
}
