//! Safe, embeddable adapter over the vendored MORK kernel's rewrite engine
//! (Phase 10.2a). Wraps [`mork::space::Space`] behind a small typed surface so
//! the reducer (Deliverable B) can drive bounded `(exec ...)` rewriting without
//! the kernel's embedding hazards leaking out:
//!
//! - **Bounded.** [`KernelSpace::run`] fires one `(exec ..)` record at a time up
//!   to a [`Budget`] (step count and/or wall-clock deadline), instead of the
//!   kernel's unbounded `metta_calculus`.
//! - **Panic-safe.** Each step is wrapped in `catch_unwind` with the panic hook
//!   suppressed, so a kernel panic becomes a recorded flag rather than an abort.
//! - **Pure path only.** We drive only `(, ..)` patterns / `(, ..)` templates
//!   (the `CompatSink`, plain trie-insert path). We never construct the IO /
//!   `(O (pure ..))` / Z3 / WASM sinks or the `done` op, so the kernel's
//!   `process::exit` is unreachable. (Grounded *execution* is the 10.4 host-call
//!   boundary; grounded *values* ride through as opaque sentinel symbols.)
//! - **Raw paths.** This is a scratch rewrite arena: encoded atoms are inserted
//!   at raw root paths (the layout kernel patterns match), distinct from
//!   [`crate::store::MorkStore`]'s namespaced layout.
//!
//! Only compiled with the `reducer` feature.

use std::panic::{self, AssertUnwindSafe};
use std::time::Instant;

use mork::space::Space;
use mork_expr::{item_byte, Tag};
use pathmap::zipper::{ZipperIteration, ZipperMoving};

use crate::reducer::Budget;

/// Maximum value representable in a compact tag payload (arity / symbol length /
/// var index must each be `< 64`).
pub const MAX_TAG_VALUE: usize = 63;

/// `(exec` path prefix: `Arity(4)` `SymbolSize(4)` `"exec"`.
const EXEC_PREFIX: [u8; 6] = [
    item_byte(Tag::Arity(4)),
    item_byte(Tag::SymbolSize(4)),
    b'e',
    b'x',
    b'e',
    b'c',
];

// --- programmatic byte builders (no text parser) ---------------------------

/// Encode a symbol (`SymbolSize(len)` + bytes).
pub fn symbol(name: &str) -> Vec<u8> {
    let bytes = name.as_bytes();
    assert!(
        !bytes.is_empty() && bytes.len() <= MAX_TAG_VALUE,
        "symbol length {} out of range 1..=63",
        bytes.len()
    );
    let mut out = Vec::with_capacity(bytes.len() + 1);
    out.push(item_byte(Tag::SymbolSize(bytes.len() as u8)));
    out.extend_from_slice(bytes);
    out
}

/// Encode the first occurrence of a variable (`$`).
pub fn new_var() -> Vec<u8> {
    vec![item_byte(Tag::NewVar)]
}

/// Encode a reference to the `i`-th (0-based) variable, matching the de Bruijn
/// convention `mork_expr::unify` expects (the same as [`crate::codec::encode_query_bytes`]).
pub fn var_ref(i: u8) -> Vec<u8> {
    assert!((i as usize) <= MAX_TAG_VALUE, "var ref {i} out of range");
    vec![item_byte(Tag::VarRef(i))]
}

/// Encode an expression: `Arity(n)` followed by the already-encoded `children`.
pub fn expr(children: &[&[u8]]) -> Vec<u8> {
    assert!(children.len() <= MAX_TAG_VALUE, "arity {} out of range", children.len());
    let mut out = Vec::new();
    out.push(item_byte(Tag::Arity(children.len() as u8)));
    for c in children {
        out.extend_from_slice(c);
    }
    out
}

/// Encode a `(, f1 f2 ..)` conjunction (the `,` functor is a one-byte symbol).
pub fn comma(factors: &[&[u8]]) -> Vec<u8> {
    let comma_sym = symbol(",");
    let mut children: Vec<&[u8]> = Vec::with_capacity(factors.len() + 1);
    children.push(&comma_sym);
    children.extend_from_slice(factors);
    expr(&children)
}

/// Build an `(exec <loc> (, <patterns>) (, <templates>))` record.
pub fn exec(loc: &[u8], patterns: &[&[u8]], templates: &[&[u8]]) -> Vec<u8> {
    let exec_sym = symbol("exec");
    let pat = comma(patterns);
    let tpl = comma(templates);
    expr(&[&exec_sym, loc, &pat, &tpl])
}

// --- the adapter -----------------------------------------------------------

/// Result of a bounded [`KernelSpace::run`].
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub struct RunStats {
    /// Number of `(exec ..)` records fired.
    pub fired: u64,
    /// Whether a kernel step panicked (caught; the run stopped).
    pub panicked: bool,
    /// Whether the run stopped on the budget (vs. running out of work).
    pub exhausted: bool,
}

/// An embeddable, bounded handle on the MORK kernel rewrite engine.
pub struct KernelSpace {
    space: Space,
}

impl Default for KernelSpace {
    fn default() -> Self {
        Self::new()
    }
}

impl KernelSpace {
    /// Create an empty kernel arena.
    pub fn new() -> Self {
        Self { space: Space::new() }
    }

    /// Insert an encoded atom or `(exec ..)` record at a raw root path.
    pub fn insert_encoded(&mut self, bytes: &[u8]) {
        self.space.btm.insert(bytes, ());
    }

    /// All stored raw paths (read-back for extraction / tests).
    pub fn paths(&self) -> Vec<Vec<u8>> {
        let mut out = Vec::new();
        let mut rz = self.space.btm.read_zipper();
        while rz.to_next_val() {
            out.push(rz.path().to_vec());
        }
        out
    }

    /// Whether an exact encoded path is stored.
    pub fn contains(&self, bytes: &[u8]) -> bool {
        self.paths().iter().any(|p| p == bytes)
    }

    /// Whether any `(exec ..)` record remains to fire.
    fn has_exec(&self) -> bool {
        let mut rz = self.space.btm.read_zipper_at_borrowed_path(&EXEC_PREFIX[..]);
        rz.to_next_val()
    }

    /// Fire `(exec ..)` records one at a time until the budget is exhausted, a
    /// step panics, or no exec remains. Each step fires exactly one record
    /// (`metta_calculus(0)`), so the budget and deadline are checked between
    /// records and a panic is contained to one step.
    pub fn run(&mut self, budget: &Budget) -> RunStats {
        let start = Instant::now();
        let mut fired = 0u64;
        let mut exhausted = false;
        let mut panicked = false;

        let prev_hook = panic::take_hook();
        panic::set_hook(Box::new(|_| {}));

        loop {
            if fired >= budget.max_steps {
                exhausted = true;
                break;
            }
            if let Some(deadline) = budget.deadline {
                if Instant::now() >= deadline {
                    exhausted = true;
                    break;
                }
            }
            if !self.has_exec() {
                break;
            }
            // `metta_calculus(0)` fires exactly the first `(exec ..)` record.
            let result = panic::catch_unwind(AssertUnwindSafe(|| {
                self.space.metta_calculus(0);
            }));
            if result.is_err() {
                panicked = true;
                break;
            }
            fired += 1;
        }

        let _ = start;
        panic::set_hook(prev_hook);
        RunStats {
            fired,
            panicked,
            exhausted,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exec_builder_shape() {
        let e = exec(&symbol("p0"), &[&symbol("x")], &[&symbol("y")]);
        assert_eq!(
            &e[..6],
            &[item_byte(Tag::Arity(4)), item_byte(Tag::SymbolSize(4)), b'e', b'x', b'e', b'c']
        );
    }

    #[test]
    fn single_rewrite_inline() {
        let mut k = KernelSpace::new();
        let pa = expr(&[&symbol("p"), &symbol("a")]);
        k.insert_encoded(&pa);
        let pat = expr(&[&symbol("p"), &new_var()]);
        let tpl = expr(&[&symbol("q"), &var_ref(0)]);
        k.insert_encoded(&exec(&symbol("p0"), &[&pat], &[&tpl]));

        let stats = k.run(&Budget::unbounded());
        assert!(!stats.panicked);
        let qa = expr(&[&symbol("q"), &symbol("a")]);
        assert!(k.contains(&qa), "expected (q a) after rewrite");
    }
}
