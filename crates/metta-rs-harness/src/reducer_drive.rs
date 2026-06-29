//! Reducer driving for the tiered backends (`TM-F`/`TM-C`).
//!
//! These are the runner-coupled reducer implementations: they need the
//! `hyperon` runner (for single-expression evaluation), so they live in the
//! harness rather than in `metta-rs`.
//!
//! - [`ReferenceReducer`] is the oracle: it evaluates one expression exactly as
//!   `Metta::run` would for a `!`-bang, via `Metta::evaluate_atom`.
//! - [`TieredReducer`] composes the Engine C relational routers and the native
//!   fine-grained evaluator (Engine A), falling back to the reference for
//!   anything outside their supported subsets (recording the deopt). The
//!   fine-grained compiled-MORK reducer was retired (zero corpus wins, the
//!   per-bang "tiered tax"); the MORK kernel is used only for Engine C's
//!   set-at-a-time relational derivation.

use hyperon::metta::runner::Metta;
use hyperon_atom::Atom;
#[cfg(feature = "reducer")]
use hyperon::metta::runner::modules::ModId;
#[cfg(feature = "reducer")]
use metta_rs::derive::{
    forward_chain, forward_chain_incremental, forward_chain_revised, forward_chain_valued,
    tabled_query, RelRule, TabBody, TabRule, ValuedRule,
};
#[cfg(feature = "reducer")]
use metta_rs::eval::{NativeEvaluator, NativeOutcome};
#[cfg(feature = "reducer")]
use metta_rs::resolve::{backward_resolve, BcProgram, BcRule};
#[cfg(feature = "reducer")]
use hyperon_atom::matcher::Bindings;
#[cfg(feature = "reducer")]
use hyperon_atom::{CustomExecute, ExecError, Grounded};
#[cfg(feature = "reducer")]
use hyperon::metta::{ARROW_SYMBOL, ATOM_TYPE_ATOM, ATOM_TYPE_UNDEFINED};
#[cfg(feature = "reducer")]
use hyperon_space::{DynSpace, Space};
#[cfg(feature = "reducer")]
use metta_rs::kernel_adapter::Budget;
#[cfg(feature = "reducer")]
use std::time::{Duration, Instant};

/// Wall-clock backstop for an Engine C in-MORK relational materialization
/// ([`metta_rs::derive`]): a heavy set-at-a-time derivation that runs past this
/// aborts to the reference rather than running unbounded. Legitimate relational
/// derivation is well under a second; this only trips on a true blow-up.
#[cfg(feature = "reducer")]
const GATE_DEADLINE: Duration = Duration::from_secs(1);

/// The set of symbol heads the stdlib reduces via `(= (head ...) _)` rules,
/// harvested from the module space *before* the user's defs are added (so it is
/// stdlib-only). The native evaluator (T4) does not model these stdlib functions
/// (`let`/`case`/`match`/`superpose`/...), so it must deopt when it meets one at
/// a redex rather than mistake it for an inert constructor.
#[cfg(feature = "reducer")]
fn stdlib_reducible_heads(metta: &Metta) -> std::collections::HashSet<String> {
    use std::borrow::Cow;
    let eq = Atom::sym("=");
    let space = metta.module_space(ModId::TOP);
    let mut heads = std::collections::HashSet::new();
    let _ = space.borrow().visit(&mut |atom: Cow<Atom>| {
        if let Atom::Expression(e) = &*atom {
            let cs = e.children();
            if cs.len() == 3 && cs[0] == eq {
                let head = match &cs[1] {
                    Atom::Expression(lhs) => lhs.children().first().cloned(),
                    other => Some(other.clone()),
                };
                if let Some(Atom::Symbol(s)) = head {
                    heads.insert(s.name().to_string());
                }
            }
        }
    });
    heads
}

/// The canonical reference path: evaluate one expression via the Hyperon
/// interpreter, reproducing `Metta::run`'s per-bang semantics.
pub struct ReferenceReducer<'a> {
    metta: &'a Metta,
}

impl<'a> ReferenceReducer<'a> {
    pub fn new(metta: &'a Metta) -> Self {
        Self { metta }
    }

    /// Evaluate one bang expression to its result multiset (or an error string).
    ///
    /// This must be the *oracle*: identical to how the `RG`/`RM` backends answer a
    /// bang, i.e. `Metta::run`. `Metta::evaluate_atom` is NOT equivalent -- it can
    /// stop before re-reducing the output of a grounded op (e.g. it returns the
    /// `(case ...)` template produced by `match` unreduced), and it panics on some
    /// inputs where `run` does not -- both observed on real programs (sparql2metta
    /// `union`, aunt-kg `baseline_formulation`). So drive the bang through `run`.
    ///
    /// The already-parsed atoms are fed directly (`&[Atom]` is a `Parser`) rather
    /// than re-serialized: a grounded space atom like `&self` does not round-trip
    /// through `Display` (it renders as multiple tokens), so a text round-trip
    /// would corrupt `(match &self ...)` / `(add-atom &self ...)` bangs.
    pub fn evaluate(&self, expr: Atom) -> Result<Vec<Atom>, String> {
        let program = [Atom::sym("!"), expr];
        self.metta
            .run(&program[..])
            .map(|groups| groups.into_iter().flatten().collect())
    }
}

/// Outcome of evaluating one bang expression through the tiered reducer.
#[derive(Clone)]
pub struct BangOutcome {
    /// The bang's result multiset, or an error (mirrors `evaluate_atom`).
    pub results: Result<Vec<Atom>, String>,
    /// Whether the bang deopted to the reference interpreter (i.e. neither the
    /// native tier nor an Engine C router answered it).
    pub deopted: bool,
    /// Whether this result depended on the (mutable) space. `false` only for a
    /// native-tier success -- native reduction never reads the space, so its
    /// result is a pure function of `(term, equations)` and the cross-bang memo
    /// may reuse it regardless of mutations. Everything else (Engine C routers,
    /// reference deopts) reads the space, so the memo keys them by the mutation
    /// epoch. Defaults to `true` (conservative/sound).
    pub space_dependent: bool,
    /// The complete set of relation heads this result read, when known (only the
    /// read-only routed engines -- tabling, revision -- can state it). `Some(..)`
    /// lets the memo reuse the result per-relation (it survives mutations to other
    /// relations); `None` (opaque reference bangs) falls back to the global epoch.
    /// Irrelevant when `space_dependent == false` (native).
    pub read_relations: Option<Vec<String>>,
}

/// The tiered reducer: route relational bangs through Engine C and fine-grained
/// reduction through the native evaluator (Engine A), deopting to the reference
/// interpreter for anything outside their supported subsets. Owns the deopt
/// handoff. `TM-F` (forced fallback) is just an instance with no native tier and
/// no equations, so every bang falls through to the reference.
pub struct TieredReducer<'a> {
    reference: ReferenceReducer<'a>,
    /// The native fine-grained evaluator (Engine A): the fine-grained tier, for
    /// linear-time symbolic equational reduction. `None` for `TM-F` / unsupported
    /// programs.
    #[cfg(feature = "reducer")]
    native: Option<NativeEvaluator>,
    /// Heads the reference would still reduce (user rules + stdlib/corelib library
    /// functions + control forms). Used to validate that a native result is a
    /// genuine normal form: if any result still contains one of these heads, the
    /// native tier stopped early (e.g. left an unmodeled stdlib call) and must
    /// deopt rather than return a non-normal-form answer.
    #[cfg(feature = "reducer")]
    reducible: std::collections::HashSet<String>,
    /// The program's `(= lhs rhs)` rules, kept so the relational auto-router can
    /// look up `(rule-engine (r1 ...))` rule definitions by name and recognize the
    /// forward-chaining idiom (Engine C).
    #[cfg(feature = "reducer")]
    equations: Vec<(Atom, Atom)>,
    /// Memoizes, per head symbol, whether the *live* TOP module space defines a
    /// `(= (head ...) $x)` rule for it. Heads loaded at runtime via `(import! ...)`
    /// (e.g. NAL/PLN library operators) are not in `equations`/`reducible` -- they
    /// only appear in the space after the import bangs run -- so a native/compiled
    /// result that still contains such a head is not a true normal form and must
    /// deopt to the reference. Queried lazily and cached (the space only grows).
    #[cfg(feature = "reducer")]
    imported_head_cache: std::cell::RefCell<std::collections::HashMap<String, bool>>,
    /// Per-rule-set closure cache for incremental relational maintenance (keyed by
    /// the `(rule-engine ...)` rule-name tuple). See [`ClosureCache`].
    #[cfg(feature = "reducer")]
    closure_cache: std::cell::RefCell<std::collections::HashMap<Vec<String>, ClosureCache>>,
    /// Cross-bang reduction memo (invalidation-aware runtime, §14.13): maps a
    /// canonical bang to `(epoch-at-caching, outcome)`. Only **side-effect-free**
    /// bangs are cached (the epoch did not move while evaluating), so replaying a
    /// cached result never skips a space mutation. A space-independent (native)
    /// result is reused regardless of mutations; a space-reading result is reused
    /// only while the relevant epoch is unchanged (per-relation when the read-set
    /// is known, else global).
    #[cfg(feature = "reducer")]
    memo: std::cell::RefCell<std::collections::HashMap<String, (MemoDep, BangOutcome)>>,
    /// Recognized backward-chaining predicates (name -> Engine BC program), exposed
    /// to the reference interpreter as tabled grounded operations so a `(PRED ..)`
    /// call accelerates *wherever* it appears -- bare, `assertEqual`-wrapped, or
    /// nested -- not just as a top-level bang. The unified "accelerated grounded
    /// operation" layer (its first consumer is Engine BC).
    #[cfg(feature = "reducer")]
    accel: std::collections::HashMap<String, std::sync::Arc<BcProgram>>,
    /// General predicate-tabling registry (§14.20): recursive read-only predicates
    /// exposed as memoizing grounded ops that delegate clause bodies to the
    /// interpreter. `None` if the program has no such predicate.
    #[cfg(feature = "reducer")]
    tabled: Option<std::rc::Rc<crate::accel_tabling::TabledRegistry>>,
}

/// What a memoized bang result depends on, for cross-bang reuse (§14.14).
#[cfg(feature = "reducer")]
enum MemoDep {
    /// Native, space-independent: reuse regardless of any mutation.
    Independent,
    /// Read-set known: reuse iff every read relation's epoch is unchanged (a
    /// mutation to an unrelated relation does not invalidate it).
    Relations(Vec<(String, u64)>),
    /// Opaque space-reading: reuse iff the global epoch is unchanged.
    Global(u64),
}

impl<'a> TieredReducer<'a> {
    /// A reducer with no native tier and no equations: every bang falls through
    /// to the reference (the `TM-F` forced-fallback backend, and the `TM-C` path
    /// when the program cannot be compiled).
    pub fn new(metta: &'a Metta) -> Self {
        Self {
            reference: ReferenceReducer::new(metta),
            #[cfg(feature = "reducer")]
            native: None,
            #[cfg(feature = "reducer")]
            reducible: std::collections::HashSet::new(),
            #[cfg(feature = "reducer")]
            equations: Vec::new(),
            #[cfg(feature = "reducer")]
            imported_head_cache: std::cell::RefCell::new(std::collections::HashMap::new()),
            #[cfg(feature = "reducer")]
            closure_cache: std::cell::RefCell::new(std::collections::HashMap::new()),
            #[cfg(feature = "reducer")]
            memo: std::cell::RefCell::new(std::collections::HashMap::new()),
            #[cfg(feature = "reducer")]
            accel: std::collections::HashMap::new(),
            #[cfg(feature = "reducer")]
            tabled: None,
        }
    }

    /// `TM-C` with the native fine-grained evaluator (Engine A) built from the
    /// scenario's equations, plus the Engine C relational routers (which read the
    /// kept `equations`).
    #[cfg(feature = "reducer")]
    pub fn with_compiled(metta: &'a Metta, equations: &[(Atom, Atom)]) -> Self {
        // The native evaluator must deopt on stdlib functions it does not model
        // (e.g. `let`/`case`/`match`); compute that head set from the module space
        // *before* the user defs are added (so it is stdlib-only).
        let stdlib_heads = stdlib_reducible_heads(metta);
        // The full set of heads the reference would still reduce: stdlib/in-TOP
        // `=` heads, the user's own rule heads, and the corelib library functions /
        // control forms native does not model. A native result containing any of
        // these is not a normal form -> deopt (see `is_normal_form`).
        let mut reducible = stdlib_heads.clone();
        for (lhs, _) in equations {
            if let Some(h) = head_name_of(lhs) {
                reducible.insert(h);
            }
        }
        reducible.extend(metta_rs::eval::reference_reducible_heads().map(str::to_string));
        let mut r = Self {
            reference: ReferenceReducer::new(metta),
            native: NativeEvaluator::compile(equations, stdlib_heads),
            reducible,
            equations: equations.to_vec(),
            imported_head_cache: std::cell::RefCell::new(std::collections::HashMap::new()),
            closure_cache: std::cell::RefCell::new(std::collections::HashMap::new()),
            memo: std::cell::RefCell::new(std::collections::HashMap::new()),
            accel: std::collections::HashMap::new(),
            tabled: None,
        };
        r.populate_accel();
        // General predicate tabling (§14.20): recognize recursive read-only
        // predicates and register them as memoizing grounded ops.
        r.tabled = crate::accel_tabling::TabledRegistry::build(
            equations,
            metta.module_space(ModId::TOP),
            metta.settings().clone(),
        );
        r
    }

    /// Recognize every backward-chaining predicate in the program (via
    /// [`parse_backward`]) and record its Engine BC program, so it can be exposed
    /// as a tabled grounded operation ([`BackwardOp`]). Compositional acceleration:
    /// a recognized `(PRED ..)` accelerates wherever the interpreter evaluates it.
    #[cfg(feature = "reducer")]
    fn populate_accel(&mut self) {
        let heads: std::collections::HashSet<String> =
            self.equations.iter().filter_map(|(l, _)| head_name_of(l)).collect();
        let mut accel = std::collections::HashMap::new();
        for h in heads {
            if let Some((prog, _relations)) = self.parse_backward(&h) {
                accel.insert(h, std::sync::Arc::new(prog));
            }
        }
        self.accel = accel;
    }

    /// Evaluate `expr` via the reference interpreter, first rewriting any
    /// recognized backward-predicate call into its grounded [`BackwardOp`] so the
    /// interpreter calls Engine BC for it in any context (the deopt path then
    /// accelerates `assertEqual`-wrapped / nested proof search).
    #[cfg(feature = "reducer")]
    fn reference_eval_accel(&self, expr: Atom) -> Result<Vec<Atom>, String> {
        let expr = if self.accel.is_empty() && self.tabled.is_none() {
            expr
        } else {
            self.rewrite_accel(&expr)
        };
        self.reference.evaluate(expr)
    }

    /// Without the reducer feature there are no accelerated grounded operations:
    /// deopt is a plain reference evaluation.
    #[cfg(not(feature = "reducer"))]
    fn reference_eval_accel(&self, expr: Atom) -> Result<Vec<Atom>, String> {
        self.reference.evaluate(expr)
    }

    /// Rewrite `atom`, replacing every `(PRED args..)` whose head is a recognized
    /// backward predicate with `(BackwardOp args..)` (recursively, so nested and
    /// wrapped calls are covered). Leaves the loaded `=` rules untouched (they stay
    /// symbol-headed in the space, so space-effect parity is preserved and they
    /// serve as the fallback if the op declines).
    #[cfg(feature = "reducer")]
    fn rewrite_accel(&self, atom: &Atom) -> Atom {
        let Atom::Expression(e) = atom else { return atom.clone() };
        let cs = e.children();
        let new_children: Vec<Atom> = cs.iter().map(|c| self.rewrite_accel(c)).collect();
        if let Some(Atom::Symbol(h)) = cs.first() {
            // Prefer the specialized backward engine; else general tabling.
            if let Some(prog) = self.accel.get(h.name()) {
                let op = BackwardOp {
                    pred: h.name().to_string(),
                    arity: cs.len() - 1,
                    prog: prog.clone(),
                    space: self.reference.metta.module_space(ModId::TOP),
                };
                let mut out = vec![Atom::gnd(op)];
                out.extend(new_children[1..].iter().cloned());
                return Atom::expr(out);
            }
            if let Some(reg) = &self.tabled {
                if reg.contains(h.name()) {
                    let op = crate::accel_tabling::TabledRegistry::grounded_op(
                        reg,
                        h.name(),
                        cs.len() - 1,
                    );
                    let mut out = vec![op];
                    out.extend(new_children[1..].iter().cloned());
                    return Atom::expr(out);
                }
            }
        }
        Atom::expr(new_children)
    }

    /// Evaluate one bang, consulting the cross-bang reduction memo first
    /// (invalidation-aware runtime, §14.13). A cached result is reused when it is
    /// space-independent (a native success) or when the mutation epoch is
    /// unchanged. The miss path caches the result only if the bang was
    /// side-effect-free (the epoch did not move while evaluating), so a replay
    /// never skips a space mutation.
    pub fn evaluate(&self, expr: Atom) -> BangOutcome {
        #[cfg(feature = "reducer")]
        {
            let key = expr.to_string();
            let pre = self.current_epoch();
            if let Some((dep, outcome)) = self.memo.borrow().get(&key) {
                if self.memo_dep_valid(dep) {
                    metta_rs::counters::record_memo_hit();
                    return outcome.clone();
                }
            }
            let outcome = self.evaluate_inner(expr);
            let post = self.current_epoch();
            // Cache only side-effect-free bangs (epoch unchanged): replaying a
            // cached result must never skip a space mutation. A side-effecting
            // bang (add-atom/remove-atom, a committing materialization) moves the
            // epoch and is therefore re-run every time.
            if pre.is_some() && pre == post {
                let dep = self.memo_dep_for(&outcome, pre.unwrap());
                self.memo.borrow_mut().insert(key, (dep, outcome.clone()));
            }
            outcome
        }
        #[cfg(not(feature = "reducer"))]
        {
            self.evaluate_inner(expr)
        }
    }

    /// The current TOP-space mutation epoch, read from the backing `MorkStore`.
    /// The TOP module space is a `ModuleSpace` wrapper whose `main` is the actual
    /// `MorkSpace`, so we downcast through both. `None` for a non-`MorkSpace`
    /// backend, which disables the memo for that backend.
    #[cfg(feature = "reducer")]
    fn current_epoch(&self) -> Option<u64> {
        use hyperon::space::module::ModuleSpace;
        let top = self.reference.metta.module_space(ModId::TOP);
        let top_ref = top.borrow();
        let module = top_ref.as_any().downcast_ref::<ModuleSpace>()?;
        let main = module.main();
        let main_ref = main.borrow();
        let mork = main_ref.as_any().downcast_ref::<metta_rs::space::MorkSpace>()?;
        let epoch = mork.store().borrow().epoch();
        Some(epoch)
    }

    /// The current per-relation epochs for `heads` (namespace + head), snapshotted
    /// for a cache whose read-set is exactly `heads`. `None` for a non-`MorkSpace`
    /// backend (falls back to the global epoch).
    #[cfg(feature = "reducer")]
    fn current_rel_epochs(&self, heads: &[String]) -> Option<Vec<(String, u64)>> {
        use hyperon::space::module::ModuleSpace;
        let top = self.reference.metta.module_space(ModId::TOP);
        let top_ref = top.borrow();
        let module = top_ref.as_any().downcast_ref::<ModuleSpace>()?;
        let main = module.main();
        let main_ref = main.borrow();
        let mork = main_ref.as_any().downcast_ref::<metta_rs::space::MorkSpace>()?;
        let store = mork.store();
        let store = store.borrow();
        let ns = mork.namespace();
        Some(heads.iter().map(|h| (h.clone(), store.rel_epoch(ns, h))).collect())
    }

    /// Classify a side-effect-free outcome's cache dependency: native ->
    /// `Independent`; a known read-set -> per-relation `Relations`; otherwise the
    /// opaque `Global` epoch (`global` = the epoch at caching).
    #[cfg(feature = "reducer")]
    fn memo_dep_for(&self, outcome: &BangOutcome, global: u64) -> MemoDep {
        if !outcome.space_dependent {
            return MemoDep::Independent;
        }
        if let Some(read) = &outcome.read_relations {
            if let Some(snapshot) = self.current_rel_epochs(read) {
                return MemoDep::Relations(snapshot);
            }
        }
        MemoDep::Global(global)
    }

    /// Whether a cached dependency is still valid against the current epochs.
    #[cfg(feature = "reducer")]
    fn memo_dep_valid(&self, dep: &MemoDep) -> bool {
        match dep {
            MemoDep::Independent => true,
            MemoDep::Relations(snapshot) => {
                let heads: Vec<String> = snapshot.iter().map(|(h, _)| h.clone()).collect();
                self.current_rel_epochs(&heads).as_deref() == Some(snapshot.as_slice())
            }
            MemoDep::Global(e) => self.current_epoch() == Some(*e),
        }
    }

    /// Evaluate one bang expression through the tiers (no memo). The public
    /// [`evaluate`](Self::evaluate) wraps this with the cross-bang reduction memo.
    fn evaluate_inner(&self, expr: Atom) -> BangOutcome {
        // Engine C relational auto-router (first): if this bang is a forward-
        // chaining `(rule-engine (r1 ...))` over recognizable rules, materialize
        // the closure in-MORK (set-at-a-time) and commit it, then let the reference
        // compute the bang's result over the now-saturated space. Sound by
        // construction: the committed facts are exactly the rules' least fixpoint
        // (which the reference would derive too), so the result and all later query
        // bangs match the oracle -- only the heavy derivation is accelerated.
        // Engine C tabling router (first): a `(unique (PRED ground..))` query over
        // a recursive relational predicate (reachability, conjunctive bodies,
        // n-ary, mutual recursion). The reference re-derives once per path
        // (exponential); the tabling engine memoizes each subgoal's answers and
        // resumes to a fixpoint (polynomial), yielding exactly the distinct answer
        // set `unique` asks for -- returned directly (no exponential reference run).
        #[cfg(feature = "reducer")]
        if let Some((results, read)) = self.try_tabled_query(&expr) {
            metta_rs::counters::record_relational_tabled();
            return BangOutcome {
                results: Ok(results),
                deopted: true,
                space_dependent: true,
                read_relations: Some(read),
            };
        }
        // Engine C in-loop truth-revision router: a recursive revised-belief query
        // `(rbfn SRC DST)` over the transitive-deduction-with-revision idiom. The
        // reference recurses per path (exponential, re-revising); the engine
        // computes the revised-belief least fixpoint directly and returns the
        // queried belief -- the same value, without the exponential reference run.
        #[cfg(feature = "reducer")]
        if let Some((results, read)) = self.try_revision_query(&expr) {
            metta_rs::counters::record_relational_revised();
            return BangOutcome {
                results: Ok(results),
                deopted: true,
                space_dependent: true,
                read_relations: Some(read),
            };
        }
        #[cfg(feature = "reducer")]
        match self.try_relational_materialize(&expr) {
            RelMaterialize::Structural => {
                // Confirm the structural closure on the reference over the now-
                // saturated space (cheap: a single not_exist pass finds no new fact).
                let results = self.reference.evaluate(expr);
                return BangOutcome { results, deopted: true, space_dependent: true, read_relations: None };
            }
            RelMaterialize::Valued => {
                // The valued belief closure is already committed. The `rule-engine`
                // bang reaches its fixpoint returning `Empty` (a no-result), and a
                // reference re-run would redo exactly the per-derivation truth work
                // we just accelerated, so return the fixpoint result directly.
                return BangOutcome { results: Ok(Vec::new()), deopted: true, space_dependent: true, read_relations: None };
            }
            RelMaterialize::No => {}
        }
        // Engine BC backward-chaining resolution: a goal-directed proof-search
        // bang `(bc depth goal)` over `&self` rules/axioms. Depth-bounded SLD
        // resolution with proof-term construction; the reference re-derives shared
        // sub-goals exponentially. Backward predicates are exposed to the reference
        // interpreter as tabled grounded operations ([`BackwardOp`], the unified
        // accelerated-grounded-operation layer), so a `(PRED ..)` call accelerates
        // wherever it appears -- `assertEqual`-wrapped or nested -- via the
        // deopt-path rewrite ([`reference_eval_accel`]). A *bare* top-level backward
        // bang is answered here directly instead, so a large answer multiset is
        // returned without the reference interpreter re-processing every result
        // (routing a bare bang through the interpreter regresses large proof sets,
        // e.g. `pc-backward` d>=2, by an answer-set-proportional factor).
        #[cfg(feature = "reducer")]
        if let Some((results, read)) = self.try_backward_resolve(&expr) {
            metta_rs::counters::record_relational_resolved();
            return BangOutcome {
                results: Ok(results),
                deopted: false,
                space_dependent: true,
                read_relations: Some(read),
            };
        }
        // Native fine-grained tier (Engine A): linear-time symbolic equational
        // reduction. It answers the deterministic recursion/arithmetic subset;
        // anything outside it deopts to the reference below.
        #[cfg(feature = "reducer")]
        if let Some(native) = &self.native {
            // A panic in native reduction is treated as a deopt, never surfaced as
            // a wrong/empty result. Native reduction is pure (it never mutates the
            // space), so discarding a panicked attempt and falling back is sound.
            let outcome =
                std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| native.reduce(&expr)));
            if let Ok(NativeOutcome::Reduced(results)) = outcome {
                // Validate it is a genuine normal form. The native tier treats a
                // head it has no rule for as an irreducible constructor, but a head
                // defined only in an `(import! ...)`-loaded module (e.g. the NAL/PLN
                // `|-`/`|~` operators) *is* reference-reducible -- returning it
                // unreduced would diverge from `Metta::run`. If any result still
                // contains such a head, discard and deopt to the reference.
                if results.iter().all(|r| self.is_normal_form(r)) {
                    // Native reduction never reads the space -> space-independent.
                    return BangOutcome { results: Ok(results), deopted: false, space_dependent: false, read_relations: None };
                }
                let results = self.reference_eval_accel(expr);
                return BangOutcome { results, deopted: true, space_dependent: true, read_relations: None };
            }
        }
        // Anything the native tier (Engine A) and Engine C routers above did not
        // answer deopts to the reference interpreter (the oracle). The fine-grained
        // compiled-MORK reducer that used to sit here was retired: it had zero
        // successful reductions on the real corpus and only added a per-bang
        // "tiered tax" (it churned the kernel, then deopted anyway). The MORK
        // kernel is reserved for Engine C's set-at-a-time relational derivation.
        let results = self.reference_eval_accel(expr);
        BangOutcome { results, deopted: true, space_dependent: true, read_relations: None }
    }

    /// True if `atom` is a normal form w.r.t. the reference: it contains no
    /// sub-expression whose symbol head is still reference-reducible (a user rule
    /// head, a stdlib/corelib `=` head, or a control form). Conservative -- only
    /// symbol heads are checked -- which is enough to catch the native tier
    /// returning unreduced `(case ...)`/`(let ...)`/library calls.
    #[cfg(feature = "reducer")]
    fn is_normal_form(&self, atom: &Atom) -> bool {
        match atom {
            Atom::Expression(e) => {
                let children = e.children();
                if let Some(Atom::Symbol(s)) = children.first() {
                    if self.reducible.contains(s.name())
                        || self.imported_head_defined(s.name(), children.len() - 1)
                    {
                        return false;
                    }
                }
                children.iter().all(|c| self.is_normal_form(c))
            }
            _ => true,
        }
    }

    /// Whether the *live* TOP module space defines a `(= (head a1..aN) $x)` rule of
    /// arity `arity` for `head` -- a runtime `import!`-loaded head not present at
    /// construction (e.g. the NAL/PLN library operators). The query uses fresh
    /// variables for the arguments, so it matches any rule of that arity regardless
    /// of its concrete LHS pattern. Cached by `head/arity` (the space only grows).
    #[cfg(feature = "reducer")]
    fn imported_head_defined(&self, head: &str, arity: usize) -> bool {
        let key = format!("{head}/{arity}");
        if let Some(known) = self.imported_head_cache.borrow().get(&key) {
            return *known;
        }
        let mut lhs_children = Vec::with_capacity(arity + 1);
        lhs_children.push(Atom::sym(head));
        for _ in 0..arity {
            lhs_children.push(Atom::Variable(
                hyperon_atom::VariableAtom::new("__nfArg").make_unique(),
            ));
        }
        let query = Atom::expr([
            Atom::sym("="),
            Atom::expr(lhs_children),
            Atom::Variable(hyperon_atom::VariableAtom::new("__nfX").make_unique()),
        ]);
        let space = self.reference.metta.module_space(ModId::TOP);
        let defined = !space.borrow().query(&query).is_empty();
        self.imported_head_cache.borrow_mut().insert(key, defined);
        defined
    }

    /// If `expr` is a forward-chaining `(rule-engine (r1 ... rn))` over rules that
    /// all match the recognized idiom (see [`parse_forward_rule`]), materialize the
    /// closure in-MORK (set-at-a-time) and commit the derived facts to the space;
    /// return `true`. Returns `false` (no effect) for anything not recognized or
    /// not supported, so the caller falls through to the normal tiers. Sound: the
    /// committed facts are the rules' least fixpoint -- exactly what the reference's
    /// `rule-engine` would materialize -- so the subsequent reference confirmation
    /// (and later query bangs) match the oracle.
    #[cfg(feature = "reducer")]
    fn try_relational_materialize(&self, expr: &Atom) -> RelMaterialize {
        let Atom::Expression(e) = expr else { return RelMaterialize::No };
        let cs = e.children();
        if cs.len() != 2 {
            return RelMaterialize::No;
        }
        // Structural (name-agnostic) trigger: the bang head must be defined as a
        // self-recursive forward-chaining *fixpoint driver* (whatever its name),
        // not the literal `rule-engine`. See [`Self::parse_fixpoint_driver`].
        let Some(driver) = op_display(&cs[0]) else { return RelMaterialize::No };
        if !self.parse_fixpoint_driver(&driver) {
            return RelMaterialize::No;
        }
        let Atom::Expression(rule_tuple) = &cs[1] else { return RelMaterialize::No };
        // Resolve each rule symbol to its `(= (name) rhs)` body, keeping the rule
        // names as the closure-cache key (the same rule-engine bang re-run reuses
        // its cached closure for incremental maintenance).
        let mut rhss: Vec<Atom> = Vec::new();
        let mut rule_names: Vec<String> = Vec::new();
        for r in rule_tuple.children() {
            let Atom::Symbol(s) = r else { return RelMaterialize::No };
            let Some(rhs) = self.lookup_rule_rhs(s.name()) else { return RelMaterialize::No };
            rhss.push(rhs);
            rule_names.push(s.name().to_string());
        }
        if rhss.is_empty() {
            return RelMaterialize::No;
        }

        // Structural path: all rules are pure relational (set closure, in-MORK).
        if let Some(rules) = rhss.iter().map(parse_forward_rule).collect::<Option<Vec<_>>>() {
            return if self.materialize_structural(&rules, &rule_names) {
                RelMaterialize::Structural
            } else {
                RelMaterialize::No
            };
        }
        // Valued path: all rules are truth-carrying (Belief closure with computed
        // truth). Anything else is unrecognized -> deopt.
        if let Some(rules) = rhss.iter().map(parse_valued_rule).collect::<Option<Vec<_>>>() {
            return if self.materialize_valued(&rules) {
                RelMaterialize::Valued
            } else {
                RelMaterialize::No
            };
        }
        RelMaterialize::No
    }

    /// Set-semantics forward-chaining closure of pure relational rules, in-MORK,
    /// with **incremental maintenance** across re-runs. The first `(rule-engine
    /// ...)` materialization for a rule-set derives from scratch; a later re-run
    /// after the KB has grown monotonically reuses the cached closure and derives
    /// only the added facts' consequences (`forward_chain_incremental`). The commit
    /// is dedup-guarded by `committed`, so re-derivation never duplicates a derived
    /// fact in the (multiset) space -- matching the reference's `not_exist` guard.
    #[cfg(feature = "reducer")]
    fn materialize_structural(&self, rules: &[RelRule], rule_names: &[String]) -> bool {
        let key = rule_names.to_vec();

        // The relations the rules read -- this closure's dependency set.
        let mut body_heads: std::collections::HashSet<String> = std::collections::HashSet::new();
        for rule in rules {
            for p in &rule.body {
                if let Some(h) = expr_head_symbol(p) {
                    body_heads.insert(h);
                }
            }
        }
        let mut dep_heads: Vec<String> = body_heads.iter().cloned().collect();
        dep_heads.sort();

        // Per-relation epoch fast-path: if none of the read relations has mutated
        // since this rule-set was last materialized, the base is identical and the
        // closure is already committed -- skip gather/derive/commit. A mutation to
        // an *unrelated* relation does not invalidate it.
        let cur_dep = self.current_rel_epochs(&dep_heads);
        if let Some(cur) = &cur_dep {
            if self.closure_cache.borrow().get(&key).map(|c| &c.dep_epochs) == Some(cur) {
                metta_rs::counters::record_relational_incremental();
                return true;
            }
        }

        let current_base = self.gather_ground_facts(&body_heads);
        let current_keys: std::collections::HashSet<String> =
            current_base.iter().map(|a| a.to_string()).collect();
        let budget = Budget {
            max_steps: 1_000_000,
            max_results: usize::MAX,
            deadline: Some(Instant::now() + GATE_DEADLINE),
        };

        // Snapshot the prior cache entry for this rule-set (clone what we need so
        // the borrow is not held across derivation).
        let prior = self
            .closure_cache
            .borrow()
            .get(&key)
            .map(|p| (p.base_keys.clone(), p.closure.clone(), p.committed.clone()));

        // Incremental iff the base grew monotonically (current is a superset of the
        // cached base); otherwise (first run, or a removal) recompute from scratch.
        let (closure, incremental) = match &prior {
            Some((base_keys, prior_closure, _)) if current_keys.is_superset(base_keys) => {
                let added: Vec<Atom> = current_base
                    .iter()
                    .filter(|a| !base_keys.contains(&a.to_string()))
                    .cloned()
                    .collect();
                match forward_chain_incremental(prior_closure, &added, rules, &budget) {
                    Some(c) => (c, true),
                    None => match forward_chain(&current_base, rules, &budget) {
                        Some(c) => (c, false),
                        None => return false,
                    },
                }
            }
            _ => match forward_chain(&current_base, rules, &budget) {
                Some(c) => (c, false),
                None => return false,
            },
        };

        // Commit only derived facts (closure minus base) not already committed.
        let mut committed = prior.map(|(_, _, c)| c).unwrap_or_default();
        let space = self.reference.metta.module_space(ModId::TOP);
        {
            let mut space = space.borrow_mut();
            for f in &closure {
                let s = f.to_string();
                if current_keys.contains(&s) {
                    continue; // a base fact -- already in the space
                }
                if committed.insert(s) {
                    space.add(f.clone());
                }
            }
        }

        // Record the read-relations' epochs *after* committing (the commit bumps
        // the derived relation's epoch, which is itself a read relation), so a
        // later run with no mutation to a read relation takes the fast-path above.
        let post_dep = self.current_rel_epochs(&dep_heads).unwrap_or_default();
        self.closure_cache.borrow_mut().insert(
            key,
            ClosureCache {
                base_keys: current_keys,
                closure,
                committed,
                dep_epochs: post_dep,
            },
        );
        if incremental {
            metta_rs::counters::record_relational_incremental();
        } else {
            metta_rs::counters::record_relational_derive();
        }
        true
    }

    /// Truth-carrying forward-chaining closure: derive `(Belief stmt tv)` facts,
    /// the truth slot computed per derivation. The structural join + dedup run in
    /// Rust (the kernel cannot evaluate the truth function); the scalar truth math
    /// is delegated to the reference reducer, which has the imported `Truth_*`
    /// rules loaded. Sound by construction (the derived beliefs are exactly the
    /// fixpoint the reference would materialize), so the subsequent reference
    /// confirmation and the best-confidence query match the oracle.
    #[cfg(feature = "reducer")]
    fn materialize_valued(&self, rules: &[ValuedRule]) -> bool {
        let mut body_heads: std::collections::HashSet<String> = std::collections::HashSet::new();
        for rule in rules {
            for p in &rule.body {
                if let Some(h) = expr_head_symbol(p) {
                    body_heads.insert(h);
                }
            }
        }
        let facts = self.gather_ground_facts(&body_heads);
        let budget = Budget {
            max_steps: 1_000_000,
            max_results: usize::MAX,
            deadline: Some(Instant::now() + GATE_DEADLINE),
        };
        // Truth evaluator: the `Truth_*` rules are pure grounded arithmetic, so
        // compute them with a focused native evaluator (Engine A) built from the
        // truth-function rules harvested from the live space -- far cheaper than a
        // full reference reduction per derivation. Fall back to the reference if
        // native declines. Deterministic: a single result, else abort (deopt).
        let truth_eqs = self.harvest_truth_equations();
        let stdlib_heads = stdlib_reducible_heads(self.reference.metta);
        let truth_native = NativeEvaluator::compile(&truth_eqs, stdlib_heads);
        let truth_eval = |e: &Atom| -> Option<Atom> {
            if let Some(nv) = &truth_native {
                let out =
                    std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| nv.reduce(e)));
                if let Ok(NativeOutcome::Reduced(mut rs)) = out {
                    if rs.len() == 1 {
                        return rs.pop();
                    }
                }
            }
            let mut rs = self.reference.evaluate(e.clone()).ok()?;
            if rs.len() == 1 {
                rs.pop()
            } else {
                None
            }
        };
        let Some(derived) = forward_chain_valued(&facts, rules, &truth_eval, &budget) else {
            return false;
        };
        let space = self.reference.metta.module_space(ModId::TOP);
        {
            let mut space = space.borrow_mut();
            for f in derived {
                space.add(f);
            }
        }
        metta_rs::counters::record_relational_derive();
        true
    }

    /// Recognize the demand-driven recursive-query idiom `(unique (PRED ground..))`
    /// where `PRED` is a *linear-recursive relational predicate* (its rules yield a
    /// ground answer template, or `match` KB facts and tail-call a tabled
    /// predicate -- see [`parse_tabled`]). Computes the distinct answer set by
    /// tabling and returns it, or `None` (caller deopts) for any unrecognized shape.
    ///
    /// Only the `unique`-wrapped form is routed: bare `(PRED ..)` is a *multiset*
    /// (one result per derivation path), whereas tabling yields the *distinct set*
    /// -- `unique` is exactly the reference operation that makes the two equal, so
    /// routing it is sound; bare queries deopt (multiplicity kept). This subsumes
    /// the former hard-coded reachability recognizer.
    /// Returns `(results, read_relations)` -- the read relations let the cross-bang
    /// memo reuse this result per-relation (it survives mutations to other relations).
    #[cfg(feature = "reducer")]
    fn try_tabled_query(&self, expr: &Atom) -> Option<(Vec<Atom>, Vec<String>)> {
        // expr = (unique (PRED arg..))
        let Atom::Expression(e) = expr else { return None };
        let cs = e.children();
        if cs.len() != 2 || op_display(&cs[0]).as_deref() != Some("unique") {
            return None;
        }
        let Atom::Expression(inner) = &cs[1] else { return None };
        let ic = inner.children();
        if ic.is_empty() {
            return None;
        }
        let Atom::Symbol(pred) = &ic[0] else { return None };
        let args = ic[1..].to_vec();
        if !args.iter().all(is_ground) {
            return None;
        }

        // Recognize the predicate's rules + the KB relations they read.
        let (rules, relations) = self.parse_tabled(pred.name())?;
        let facts = self.gather_ground_facts(&relations);
        let budget = Budget {
            max_steps: 5_000_000,
            max_results: usize::MAX,
            deadline: Some(Instant::now() + GATE_DEADLINE),
        };
        let results = tabled_query(&rules, pred.name(), &args, &facts, &budget)?;
        let mut read: Vec<String> = relations.into_iter().collect();
        read.sort();
        Some((results, read))
    }

    /// Collect and parse the rules of tabled predicate `pred` (and, transitively,
    /// any predicate it tail-calls) into [`TabRule`]s, plus the set of KB relation
    /// symbols their `match` bodies read (for fact gathering). Returns `None` if
    /// any rule is outside the recognized grammar (so the caller deopts):
    ///   (= (PRED params..) TEMPLATE)                          [ground answer]
    ///   (= (PRED params..) (match &self PAT|(, PAT..) CONT))  [match then continue]
    ///   (= (PRED params..) (PRED2 args..))                    [tail call, in CONT]
    #[cfg(feature = "reducer")]
    fn parse_tabled(
        &self,
        pred: &str,
    ) -> Option<(Vec<TabRule>, std::collections::HashSet<String>)> {
        let defined: std::collections::HashSet<String> =
            self.equations.iter().filter_map(|(lhs, _)| head_name_of(lhs)).collect();
        let stdlib_heads = stdlib_reducible_heads(self.reference.metta);
        let mut rules: Vec<TabRule> = Vec::new();
        let mut relations: std::collections::HashSet<String> = std::collections::HashSet::new();
        let mut worklist: Vec<String> = vec![pred.to_string()];
        let mut done: std::collections::HashSet<String> = std::collections::HashSet::new();

        while let Some(p) = worklist.pop() {
            if !done.insert(p.clone()) {
                continue;
            }
            let mut found = false;
            for (lhs, rhs) in &self.equations {
                let Atom::Expression(le) = lhs else { continue };
                let lc = le.children();
                let Some(Atom::Symbol(h)) = lc.first() else { continue };
                if h.name() != p {
                    continue;
                }
                found = true;
                let params = lc[1..].to_vec();
                let body =
                    self.parse_tab_body(rhs, &defined, &stdlib_heads, &mut relations, &mut worklist)?;
                rules.push(TabRule { pred: p.clone(), params, body });
            }
            // A tail-called predicate with no rules is unrecognized.
            if !found {
                return None;
            }
        }
        Some((rules, relations))
    }

    /// Parse one tabled-rule RHS into a [`TabBody`] (see [`parse_tabled`]); records
    /// KB relations into `relations` and newly-referenced predicates into
    /// `worklist`. Returns `None` for any unrecognized form.
    #[cfg(feature = "reducer")]
    fn parse_tab_body(
        &self,
        rhs: &Atom,
        defined: &std::collections::HashSet<String>,
        stdlib_heads: &std::collections::HashSet<String>,
        relations: &mut std::collections::HashSet<String>,
        worklist: &mut Vec<String>,
    ) -> Option<TabBody> {
        if let Atom::Expression(e) = rhs {
            let cs = e.children();
            // (match &self PAT|(, PAT..) CONT)
            if cs.len() == 4 && op_display(&cs[0]).as_deref() == Some("match") {
                let pats = match &cs[2] {
                    Atom::Expression(pe)
                        if pe.children().first().and_then(op_display).as_deref() == Some(",") =>
                    {
                        pe.children()[1..].to_vec()
                    }
                    other => vec![other.clone()],
                };
                if pats.is_empty() {
                    return None;
                }
                for p in &pats {
                    let h = expr_head_symbol(p)?;
                    relations.insert(h);
                }
                let cont =
                    self.parse_tab_body(&cs[3], defined, stdlib_heads, relations, worklist)?;
                return Some(TabBody::Match { pats, cont: Box::new(cont) });
            }
            // (PRED2 args..) -- a tail call to a defined (tabled) predicate.
            if let Some(Atom::Symbol(h)) = cs.first() {
                if defined.contains(h.name()) {
                    worklist.push(h.name().to_string());
                    return Some(TabBody::TailCall {
                        pred: h.name().to_string(),
                        args: cs[1..].to_vec(),
                    });
                }
            }
        }
        // Otherwise an answer template: must be a pure data term (variables /
        // constructor symbols only -- no defined-predicate call, stdlib-reducible
        // head, or grounded value that the reference would reduce further).
        if is_pure_answer_template(rhs, defined, stdlib_heads) {
            Some(TabBody::Answer(rhs.clone()))
        } else {
            None
        }
    }

    /// Top-level fast-path for a *bare* backward bang `(PRED arg..)`: run Engine BC
    /// directly and return the answer multiset, bypassing the reference interpreter
    /// (which would re-process every result -- an answer-set-proportional cost on
    /// large proof sets). Wrapped/nested `(PRED ..)` calls instead go through the
    /// grounded [`BackwardOp`] via [`reference_eval_accel`]. `None` (caller falls
    /// through) for any non-bare / unrecognized shape.
    #[cfg(feature = "reducer")]
    fn try_backward_resolve(&self, expr: &Atom) -> Option<(Vec<Atom>, Vec<String>)> {
        let Atom::Expression(e) = expr else { return None };
        let cs = e.children();
        if cs.len() < 2 {
            return None;
        }
        let Atom::Symbol(pred) = &cs[0] else { return None };
        let prog = self.accel.get(pred.name())?;
        let args: Vec<Atom> = cs[1..].iter().map(to_peano_arg).collect();
        let space = self.reference.metta.module_space(ModId::TOP);
        let query = |pat: &Atom| -> Vec<Bindings> { space.borrow().query(pat).into_iter().collect() };
        let eval = |a: &Atom| -> Option<Atom> { ground_eval(a) };
        let budget = Budget {
            max_steps: 50_000_000,
            max_results: usize::MAX,
            deadline: Some(Instant::now() + GATE_DEADLINE),
        };
        let results = backward_resolve(prog, &args, &query, &eval, &budget)?;
        // The read relations are the predicate's `match &self` KB tags; recompute
        // them so the cross-bang memo can reuse this result per-relation.
        let (_, relations) = self.parse_backward(pred.name())?;
        let mut read: Vec<String> = relations.into_iter().collect();
        read.sort();
        Some((results, read))
    }

    /// Collect `PRED`'s rules into a [`BcProgram`] if every rule body is in the
    /// supported backward fragment (`match &self` over a symbol-headed KB tag,
    /// `let*`, self-recursion on `PRED`, and pure proof-term construction), with
    /// at least one non-recursive base rule. Records the KB relation tags read.
    /// `None` for any unsupported form (so the caller deopts).
    #[cfg(feature = "reducer")]
    fn parse_backward(
        &self,
        pred: &str,
    ) -> Option<(BcProgram, std::collections::HashSet<String>)> {
        let defined: std::collections::HashSet<String> =
            self.equations.iter().filter_map(|(lhs, _)| head_name_of(lhs)).collect();
        let stdlib_heads = stdlib_reducible_heads(self.reference.metta);
        let mut rules: Vec<BcRule> = Vec::new();
        let mut relations: std::collections::HashSet<String> = std::collections::HashSet::new();
        let mut found = false;
        let mut has_base = false;
        for (lhs, rhs) in &self.equations {
            let Atom::Expression(le) = lhs else { continue };
            let lc = le.children();
            let Some(Atom::Symbol(h)) = lc.first() else { continue };
            if h.name() != pred {
                continue;
            }
            found = true;
            let params = lc[1..].to_vec();
            if params.is_empty() {
                return None;
            }
            let mut recurses = false;
            let mut has_match = false;
            if !self.bc_body_ok(
                rhs,
                pred,
                &defined,
                &stdlib_heads,
                &mut relations,
                &mut recurses,
                &mut has_match,
            ) {
                return None;
            }
            // A non-recursive (base) clause must look up the KB via `match &self`
            // -- this is what distinguishes the goal-directed backward idiom from
            // a forward/echo recursion (e.g. `fc`) the engine does not model. Such
            // a pure-echo base rule deopts the whole predicate.
            if !recurses && !has_match {
                return None;
            }
            if !recurses {
                has_base = true;
            }
            rules.push(BcRule { params, body: rhs.clone() });
        }
        if !found || !has_base {
            return None;
        }
        Some((BcProgram { pred: pred.to_string(), rules }, relations))
    }

    /// Verify a backward-rule body is in the interpreter's fragment, recording KB
    /// relations and whether it self-recurses on `pred`. Anything else (control
    /// forms, other defined predicates, grounded ops, conjunctive `match`) makes
    /// it return `false` so the program deopts.
    #[cfg(feature = "reducer")]
    #[allow(clippy::too_many_arguments)]
    fn bc_body_ok(
        &self,
        body: &Atom,
        pred: &str,
        defined: &std::collections::HashSet<String>,
        stdlib_heads: &std::collections::HashSet<String>,
        relations: &mut std::collections::HashSet<String>,
        recurses: &mut bool,
        has_match: &mut bool,
    ) -> bool {
        if let Atom::Expression(e) = body {
            let cs = e.children();
            // (match SPACE PAT TEMPLATE) -- single symbol-headed pattern. The
            // space arg is `&self` (a grounded space once loaded); the engine
            // queries the top module space, so a program matching a *different*
            // named space would diverge and be caught by the gate.
            if cs.len() == 4 && op_display(&cs[0]).as_deref() == Some("match") {
                // The pattern is either a single symbol-headed KB tag, or a
                // conjunction `(, p1 p2 ..)` of such patterns (the engine
                // evaluates conjuncts left-to-right, threading bindings). Record
                // every conjunct's head as a read relation (for memo invalidation).
                match &cs[2] {
                    Atom::Expression(pe)
                        if pe.children().first().and_then(op_display).as_deref()
                            == Some(",") =>
                    {
                        let conj = &pe.children()[1..];
                        if conj.is_empty() {
                            return false;
                        }
                        for p in conj {
                            let Some(h) = expr_head_symbol(p) else { return false };
                            relations.insert(h);
                        }
                    }
                    other => {
                        let Some(h) = expr_head_symbol(other) else { return false };
                        relations.insert(h);
                    }
                }
                *has_match = true;
                return self
                    .bc_body_ok(&cs[3], pred, defined, stdlib_heads, relations, recurses, has_match);
            }
            // (let* ((P R) ..) BODY)
            if cs.len() == 3 && op_display(&cs[0]).as_deref() == Some("let*") {
                let Atom::Expression(binds) = &cs[1] else { return false };
                for b in binds.children() {
                    let Atom::Expression(be) = b else { return false };
                    let bc = be.children();
                    if bc.len() != 2 {
                        return false;
                    }
                    // The binding RHS must itself be in the fragment.
                    if !self
                        .bc_body_ok(&bc[1], pred, defined, stdlib_heads, relations, recurses, has_match)
                    {
                        return false;
                    }
                }
                return self
                    .bc_body_ok(&cs[2], pred, defined, stdlib_heads, relations, recurses, has_match);
            }
            // Self-recursion `(PRED args..)`.
            if let Some(Atom::Symbol(h)) = cs.first() {
                if h.name() == pred {
                    *recurses = true;
                    return cs[1..]
                        .iter()
                        .all(|a| is_pure_answer_template(a, defined, stdlib_heads));
                }
            }
            // A whitelisted pure grounded combinator (arithmetic/comparison, e.g.
            // `(* $pa $pg)` combining probabilities): the engine evaluates it via
            // the grounded-eval callback. Allow it with grounded-evalable args so a
            // truth/probability `let*` binding routes instead of deopting.
            if grounded_arith_head(&cs[0], defined) {
                return cs[1..].iter().all(|a| is_grounded_evalable(a, defined, stdlib_heads));
            }
            // Reject any other special form / call the engine does not model
            // (plain `let`, `if`, `case`, a thunk call `($f)`, a grounded op, ..)
            // -- `is_pure_answer_template` would mistake these for constructor data.
            if let Some(op) = op_display(&cs[0]) {
                if op == "let"
                    || op == "if"
                    || op == "case"
                    || defined.contains(&op)
                    || stdlib_heads.contains(&op)
                {
                    return false;
                }
            } else if !matches!(cs.first(), Some(Atom::Symbol(_))) {
                // A non-symbol head (e.g. a variable-headed call `($rb)`) that is
                // not the recognized recursion: not a constructor we can trust.
                return false;
            }
        }
        // Otherwise: a constructed proof/value term (no defined-pred/stdlib/grounded head).
        is_pure_answer_template(body, defined, stdlib_heads)
    }

    /// Recognize the in-loop truth-revision query `(rbfn SRC DST)` where `rbfn`
    /// is the revised-belief function over the transitive-deduction-with-revision
    /// idiom, and `SRC`/`DST` are ground symbols. Computes the revised-belief
    /// least fixpoint in Rust and returns the queried belief (`[tv]`, or `[]` when
    /// `SRC` does not reach `DST` -- matching the reference's no-result), or `None`
    /// (caller falls through) for an unrecognized shape / unsupported graph.
    /// Returns `(results, read_relations)` (read-set = the base edge relation) so
    /// the cross-bang memo can reuse this belief per-relation.
    #[cfg(feature = "reducer")]
    fn try_revision_query(&self, expr: &Atom) -> Option<(Vec<Atom>, Vec<String>)> {
        // expr = (rbfn SRC DST)
        let Atom::Expression(e) = expr else { return None };
        let cs = e.children();
        if cs.len() != 3 {
            return None;
        }
        let Atom::Symbol(rbfn) = &cs[0] else { return None };
        let Atom::Symbol(_) = &cs[1] else { return None };
        let Atom::Symbol(_) = &cs[2] else { return None };
        let src = cs[1].to_string();
        let dst = cs[2].to_string();

        // Confirm the revising idiom and extract the relation + truth functions.
        let idiom = self.parse_revision(rbfn.name())?;

        // Gather ground `(EDGE a c tv)` facts as (a, c, tv) triples.
        let mut heads = std::collections::HashSet::new();
        heads.insert(idiom.edge.clone());
        let edges: Vec<(Atom, Atom, Atom)> = self
            .gather_ground_facts(&heads)
            .into_iter()
            .filter_map(|f| match f {
                Atom::Expression(fe) => {
                    let c = fe.children();
                    if c.len() == 4 {
                        Some((c[1].clone(), c[2].clone(), c[3].clone()))
                    } else {
                        None
                    }
                }
                _ => None,
            })
            .collect();
        if edges.is_empty() {
            return None;
        }

        // Truth evaluator: native over the harvested `Truth_*` rules, reference
        // fallback. `Truth_Revision` uses `let*`, which the native evaluator
        // declines to compile, so it falls back to the (costly) reference per
        // call; the truth functions are pure, so memoize on the ground expression
        // -- the recompute-all rounds re-evaluate the same expressions, and
        // without the memo the per-call reference reduction is O(rounds x stmts)
        // and blows the gate deadline at scale.
        let truth_eqs = self.harvest_truth_equations();
        let stdlib_heads = stdlib_reducible_heads(self.reference.metta);
        let truth_native = NativeEvaluator::compile(&truth_eqs, stdlib_heads);
        // A truth value is fully reduced only when it no longer mentions the
        // deduction/revision functions. The focused native evaluator can report
        // "reduced" while leaving an imported `let*` function (e.g. lib_nal's
        // `Truth_Revision`) un-applied; such a result must be rejected and
        // recomputed by the reference, else a stuck `(Truth_* ...)` term would be
        // committed as a belief and diverge from the oracle.
        let reduced_ok = |a: &Atom| !mentions_any(a, &[&idiom.deduct, &idiom.revise]);
        let memo: std::cell::RefCell<std::collections::HashMap<String, Atom>> =
            std::cell::RefCell::new(std::collections::HashMap::new());
        let truth_eval = |e: &Atom| -> Option<Atom> {
            let key = e.to_string();
            if let Some(v) = memo.borrow().get(&key) {
                return Some(v.clone());
            }
            let computed = (|| {
                if let Some(nv) = &truth_native {
                    let out =
                        std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| nv.reduce(e)));
                    if let Ok(NativeOutcome::Reduced(mut rs)) = out {
                        if rs.len() == 1 {
                            let r = rs.pop().unwrap();
                            if reduced_ok(&r) {
                                return Some(r);
                            }
                        }
                    }
                }
                let mut rs = self.reference.evaluate(e.clone()).ok()?;
                if rs.len() == 1 {
                    rs.pop().filter(|r| reduced_ok(r))
                } else {
                    None
                }
            })();
            if let Some(v) = &computed {
                memo.borrow_mut().insert(key, v.clone());
            }
            computed
        };

        let budget = Budget {
            max_steps: 1_000_000,
            max_results: usize::MAX,
            deadline: Some(Instant::now() + GATE_DEADLINE),
        };
        let beliefs =
            forward_chain_revised(&edges, &idiom.deduct, &idiom.revise, &truth_eval, &budget)?;

        // Return the queried belief; no result if SRC does not reach DST (the
        // reference's `(rbfn SRC DST)` likewise reduces to a no-result there).
        let read = vec![idiom.edge.clone()];
        for (a, c, tv) in beliefs {
            if a.to_string() == src && c.to_string() == dst {
                return Some((vec![tv], read));
            }
        }
        Some((Vec::new(), read))
    }

    /// Verify the program's equations define `rbfn` as the revised-belief function
    /// over the transitive-deduction-with-revision idiom, returning the base edge
    /// relation and the deduction/revision truth-function names:
    ///   (= (rbfn $a $c) (let $ds (collapse (deriv $a $c)) (case $ds (...(($x $y) (REVISE $x $y))...))))
    ///   (= (deriv $a $c) (match &self (EDGE $a $c $t) $t))                                  [lift]
    ///   (= (deriv $a $c) (match &self (EDGE $b $c $tbc) (DEDUCT (rbfn $a $b) $tbc)))         [deduce]
    /// Returns `None` if any rule is missing or any other shape is present.
    #[cfg(feature = "reducer")]
    fn parse_revision(&self, rbfn: &str) -> Option<RevisionIdiom> {
        // 1) the rb rule: extract the derivation-function name and revise function.
        let mut deriv_name: Option<String> = None;
        let mut revise: Option<String> = None;
        for (lhs, rhs) in &self.equations {
            let Atom::Expression(le) = lhs else { continue };
            let lc = le.children();
            if lc.len() != 3 || op_display(&lc[0]).as_deref() != Some(rbfn) {
                continue;
            }
            // rhs = (let $ds (collapse (deriv $a $c)) (case $ds BRANCHES))
            let Atom::Expression(re) = rhs else { return None };
            let rc = re.children();
            if rc.len() != 4 || op_display(&rc[0]).as_deref() != Some("let") {
                return None;
            }
            let Atom::Expression(coll) = &rc[2] else { return None };
            let cc = coll.children();
            if cc.len() != 2 || op_display(&cc[0]).as_deref() != Some("collapse") {
                return None;
            }
            deriv_name = expr_head_symbol(&cc[1]);
            // The fold is either the pairwise `(case $ds ...)` (<=2 shape) or an
            // N-way fold helper `(revise-fold (isort $ds))` (the foldl shape).
            // For the case shape, extract the revise fn from the `($x $y)` branch;
            // for the foldl shape, it is found via the `foldl-atom` scan below.
            if let Atom::Expression(case) = &rc[3] {
                let casec = case.children();
                if casec.len() == 3 && op_display(&casec[0]).as_deref() == Some("case") {
                    if let Some(Atom::Expression(branches)) = casec.get(2) {
                        for br in branches.children() {
                            if let Atom::Expression(pair) = br {
                                let pc = pair.children();
                                if pc.len() == 2 {
                                    if let Atom::Expression(tmpl) = &pc[1] {
                                        let tc = tmpl.children();
                                        if tc.len() == 3
                                            && matches!(&tc[1], Atom::Variable(_))
                                            && matches!(&tc[2], Atom::Variable(_))
                                        {
                                            revise = op_display(&tc[0]);
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        let deriv_name = deriv_name?;
        // N-way (foldl) shape: find the revise fn applied inside a `foldl-atom`.
        let revise = revise.or_else(|| self.find_foldl_combiner())?;

        // 2) the two derivation rules: lift (extract EDGE) and deduce (EDGE+DEDUCT).
        let mut edge: Option<String> = None;
        let mut deduct: Option<String> = None;
        let mut have_lift = false;
        for (lhs, rhs) in &self.equations {
            let Atom::Expression(le) = lhs else { continue };
            let lc = le.children();
            if lc.len() != 3 || op_display(&lc[0]).as_deref() != Some(deriv_name.as_str()) {
                continue;
            }
            // rhs = (match &self (EDGE ...) TEMPLATE)
            let Atom::Expression(re) = rhs else { return None };
            let rc = re.children();
            if rc.len() != 4 || op_display(&rc[0]).as_deref() != Some("match") {
                return None;
            }
            let Atom::Expression(pat) = &rc[2] else { return None };
            if pat.children().len() != 4 {
                return None;
            }
            let edge_sym = expr_head_symbol(&rc[2])?;
            if let Some(prev) = &edge {
                if prev != &edge_sym {
                    return None; // inconsistent relations
                }
            } else {
                edge = Some(edge_sym);
            }
            match &rc[3] {
                // lift: template is the truth variable.
                Atom::Variable(_) => have_lift = true,
                // deduce: template is (DEDUCT (rbfn $a $b) $tbc).
                Atom::Expression(tmpl) => {
                    let tc = tmpl.children();
                    if tc.len() != 3 {
                        return None;
                    }
                    if expr_head_symbol(&tc[1]).as_deref() != Some(rbfn) {
                        return None;
                    }
                    deduct = op_display(&tc[0]);
                }
                _ => return None,
            }
        }

        match (edge, deduct, have_lift) {
            (Some(edge), Some(deduct), true) => Some(RevisionIdiom { edge, deduct, revise }),
            _ => None,
        }
    }

    /// Find the binary revise function applied inside an N-way fold helper, i.e. a
    /// subexpression `(foldl-atom L I $acc $x (REVISE $acc $x))` anywhere in the
    /// program's equations; returns `REVISE`. This recovers the revise function for
    /// the foldl-shaped `rb` idiom (where it is inside a `revise-fold` helper).
    #[cfg(feature = "reducer")]
    fn find_foldl_combiner(&self) -> Option<String> {
        fn walk(a: &Atom) -> Option<String> {
            if let Atom::Expression(e) = a {
                let cs = e.children();
                // (foldl-atom $list $init $acc $x (REVISE $acc $x))
                if cs.len() == 6 && op_display(&cs[0]).as_deref() == Some("foldl-atom") {
                    if let (Atom::Variable(acc), Atom::Variable(x), Atom::Expression(comb)) =
                        (&cs[3], &cs[4], &cs[5])
                    {
                        let cc = comb.children();
                        if cc.len() == 3 {
                            if let (Atom::Variable(a1), Atom::Variable(a2)) = (&cc[1], &cc[2]) {
                                if a1.name() == acc.name() && a2.name() == x.name() {
                                    return op_display(&cc[0]);
                                }
                            }
                        }
                    }
                }
                for c in cs {
                    if let Some(f) = walk(c) {
                        return Some(f);
                    }
                }
            }
            None
        }
        self.equations.iter().find_map(|(_, rhs)| walk(rhs))
    }

    /// Whether the bang head `name` denotes a forward-chaining *fixpoint driver*
    /// -- the structural, name-agnostic replacement for the retired literal
    /// `rule-engine` head check.
    ///
    /// - If `name` is defined *inline* (in the program's own equations), it is
    ///   admitted only when some definition is the saturation-loop shape
    ///   `(= (name $p) (if CHECK Empty (name $p)))` (a self-recursive `if`/`Empty`
    ///   driver, the else-branch re-calling `name` on the same param). This is
    ///   **precise**: an inline 1-arity head of any other shape (e.g. a
    ///   non-saturating `(= (apply-once $rs) ..)`) is rejected. `CHECK` is left
    ///   unconstrained -- pinning it to `applic-checker`/`rule-applicator` would
    ///   merely move the name-key.
    /// - If `name` has *no* inline definition, it is an `import!`-ed driver
    ///   (e.g. `clr`/`clr2`'s `very_simple_inference_engine`), which lives in a
    ///   module dependency and is **not** enumerable from the TOP space. It is
    ///   admitted; the per-rule [`parse_forward_rule`]/[`parse_valued_rule`]
    ///   validation the caller still applies (and the RG-vs-TM-C differential
    ///   gate) is the structural signal and soundness backstop.
    #[cfg(feature = "reducer")]
    fn parse_fixpoint_driver(&self, name: &str) -> bool {
        let mut has_inline = false;
        for (lhs, rhs) in &self.equations {
            // lhs = (name $p): a 1-arity head whose param is a single variable.
            let Atom::Expression(le) = lhs else { continue };
            let lc = le.children();
            if lc.len() != 2 || op_display(&lc[0]).as_deref() != Some(name) {
                continue;
            }
            has_inline = true;
            let Atom::Variable(param) = &lc[1] else { continue };
            let param = param.name();
            // rhs = (if CHECK Empty (name $p)) -- the saturation loop.
            let Atom::Expression(re) = rhs else { continue };
            let rc = re.children();
            if rc.len() != 4
                || op_display(&rc[0]).as_deref() != Some("if")
                || op_display(&rc[2]).as_deref() != Some("Empty")
            {
                continue;
            }
            let Atom::Expression(els) = &rc[3] else { continue };
            let ec = els.children();
            if ec.len() == 2
                && op_display(&ec[0]).as_deref() == Some(name)
                && matches!(&ec[1], Atom::Variable(v) if v.name() == param)
            {
                return true;
            }
        }
        // Inline def(s) present but none matched -> reject (precise). No inline
        // def -> imported driver -> admit (see doc).
        !has_inline
    }

    /// The RHS of the program's `(= (name) rhs)` rule, if any (a 0-arity head, as
    /// `rule-engine` rules are defined).
    #[cfg(feature = "reducer")]
    fn lookup_rule_rhs(&self, name: &str) -> Option<Atom> {
        self.equations.iter().find_map(|(lhs, rhs)| match lhs {
            Atom::Expression(e) => match e.children() {
                [Atom::Symbol(s)] if s.name() == name => Some(rhs.clone()),
                _ => None,
            },
            _ => None,
        })
    }

    /// The `(= (Truth_* ...) rhs)` rules in the live TOP space (loaded from the
    /// program or an `import!`-ed library). These are pure grounded-arithmetic
    /// truth functions; a focused native evaluator built from them computes belief
    /// truths during the valued closure without a full reference reduction.
    #[cfg(feature = "reducer")]
    fn harvest_truth_equations(&self) -> Vec<(Atom, Atom)> {
        use std::borrow::Cow;
        let space = self.reference.metta.module_space(ModId::TOP);
        let mut eqs = Vec::new();
        let _ = space.borrow().visit(&mut |atom: Cow<Atom>| {
            if let Atom::Expression(e) = atom.as_ref() {
                let cs = e.children();
                if cs.len() == 3 && op_display(&cs[0]).as_deref() == Some("=") {
                    if let Some(h) = head_name_of(&cs[1]) {
                        // Truth functions plus the small numeric helpers they call
                        // (`min`/`max`, used by `Truth_Revision`), so the native
                        // evaluator can reduce them without a per-call reference
                        // fallback (which would blow the gate deadline at scale).
                        if h.starts_with("Truth") || h == "min" || h == "max" {
                            eqs.push((cs[1].clone(), cs[2].clone()));
                        }
                    }
                }
            }
        });
        eqs
    }

    /// Ground atoms in the TOP space whose head symbol is in `body_heads` (the
    /// relations the rules read), to seed the derivation.
    #[cfg(feature = "reducer")]
    fn gather_ground_facts(&self, body_heads: &std::collections::HashSet<String>) -> Vec<Atom> {
        use std::borrow::Cow;
        let space = self.reference.metta.module_space(ModId::TOP);
        let mut facts = Vec::new();
        let _ = space.borrow().visit(&mut |atom: Cow<Atom>| {
            if let Some(h) = expr_head_symbol(&atom) {
                if body_heads.contains(&h) && is_ground(&atom) {
                    facts.push(atom.into_owned());
                }
            }
        });
        facts
    }
}

/// The symbol head of a rule LHS (`(head ...)` -> `head`, or a bare symbol).
#[cfg(feature = "reducer")]
fn head_name_of(lhs: &Atom) -> Option<String> {
    match lhs {
        Atom::Expression(e) => match e.children().first() {
            Some(Atom::Symbol(s)) => Some(s.name().to_string()),
            _ => None,
        },
        Atom::Symbol(s) => Some(s.name().to_string()),
        _ => None,
    }
}

/// The "operator" name of an atom for idiom recognition: a symbol's name, or a
/// grounded op's `Display` (e.g. `match`, `add-atom` are grounded).
#[cfg(feature = "reducer")]
fn op_display(a: &Atom) -> Option<String> {
    match a {
        Atom::Symbol(s) => Some(s.name().to_string()),
        Atom::Grounded(_) => Some(format!("{a}")),
        _ => None,
    }
}

/// The leading symbol of an expression `(head ...)`.
#[cfg(feature = "reducer")]
fn expr_head_symbol(a: &Atom) -> Option<String> {
    if let Atom::Expression(e) = a {
        if let Some(Atom::Symbol(s)) = e.children().first() {
            return Some(s.name().to_string());
        }
    }
    None
}

/// A recognized backward-chaining predicate exposed to the Hyperon reference
/// interpreter as a **tabled grounded operation**: when the interpreter evaluates
/// `(PRED args..)` (bare, `assertEqual`-wrapped, or nested) it calls Engine BC
/// ([`backward_resolve`]) instead of the program's `=` rules. Args are typed
/// `Atom` (passed raw/unevaluated, like `match`); on an unsupported shape or
/// budget exhaustion it re-emits the symbol-headed call so the interpreter falls
/// back to the program's `=` rules (reference semantics). Differential-gated.
#[cfg(feature = "reducer")]
#[derive(Clone)]
struct BackwardOp {
    pred: String,
    arity: usize,
    prog: std::sync::Arc<BcProgram>,
    space: DynSpace,
}

#[cfg(feature = "reducer")]
impl std::fmt::Display for BackwardOp {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.pred)
    }
}

#[cfg(feature = "reducer")]
impl std::fmt::Debug for BackwardOp {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "BackwardOp({}/{})", self.pred, self.arity)
    }
}

#[cfg(feature = "reducer")]
impl PartialEq for BackwardOp {
    fn eq(&self, other: &Self) -> bool {
        self.pred == other.pred && self.arity == other.arity
    }
}

#[cfg(feature = "reducer")]
impl Grounded for BackwardOp {
    fn type_(&self) -> Atom {
        // (-> Atom .. Atom %Undefined%): each arg typed `Atom` so it is passed
        // raw/unevaluated (the goal pattern must not be reduced), like `match`.
        let mut t = Vec::with_capacity(self.arity + 2);
        t.push(ARROW_SYMBOL);
        for _ in 0..self.arity {
            t.push(ATOM_TYPE_ATOM);
        }
        t.push(ATOM_TYPE_UNDEFINED);
        Atom::expr(t)
    }

    fn as_execute(&self) -> Option<&dyn CustomExecute> {
        Some(self)
    }
}

#[cfg(feature = "reducer")]
impl CustomExecute for BackwardOp {
    fn execute(&self, args: &[Atom]) -> Result<Vec<Atom>, ExecError> {
        let space = self.space.clone();
        let query = |pat: &Atom| -> Vec<Bindings> { space.borrow().query(pat).into_iter().collect() };
        let eval = |a: &Atom| -> Option<Atom> { ground_eval(a) };
        let budget = Budget {
            max_steps: 50_000_000,
            max_results: usize::MAX,
            deadline: Some(Instant::now() + GATE_DEADLINE),
        };
        let pargs: Vec<Atom> = args.iter().map(to_peano_arg).collect();
        match backward_resolve(&self.prog, &pargs, &query, &eval, &budget) {
            Some(results) => {
                metta_rs::counters::record_relational_resolved();
                Ok(results)
            }
            None => {
                // Decline -> re-emit the symbol-headed call; the interpreter then
                // evaluates it via the program's `=` rules (reference semantics).
                let mut call = vec![Atom::sym(self.pred.as_str())];
                call.extend(args.iter().cloned());
                Ok(vec![Atom::expr(call)])
            }
        }
    }
}

/// Self-contained recursive evaluator for a grounded-combinator term (e.g.
/// `(* 0.8 0.6)`): evaluate args, then invoke the grounded head's own `execute`
/// directly (no re-entrant `Metta::run`). Returns `None` for a non-grounded head
/// or a non-single result -- the recognizer only admits whitelisted arithmetic
/// here, so this stays bounded and side-effect-free.
#[cfg(feature = "reducer")]
fn ground_eval(a: &Atom) -> Option<Atom> {
    let Atom::Expression(e) = a else { return Some(a.clone()) };
    let cs = e.children();
    if cs.is_empty() {
        return Some(a.clone());
    }
    let mut ev = Vec::with_capacity(cs.len() - 1);
    for c in &cs[1..] {
        ev.push(ground_eval(c)?);
    }
    let Atom::Grounded(g) = &cs[0] else { return None };
    let ex = g.as_grounded().as_execute()?;
    let mut r = ex.execute(&ev).ok()?;
    if r.len() == 1 {
        Some(r.pop().unwrap())
    } else {
        None
    }
}

/// Convert a `(fromNumber N)` depth argument to a Peano `(S^N Z)` so Engine BC's
/// recursion terminates structurally (the counter shrinks each step). Other
/// arguments pass through unchanged.
#[cfg(feature = "reducer")]
fn to_peano_arg(a: &Atom) -> Atom {
    if let Atom::Expression(e) = a {
        let cs = e.children();
        if cs.len() == 2 && op_display(&cs[0]).as_deref() == Some("fromNumber") {
            if let Ok(n) = cs[1].to_string().parse::<u64>() {
                if n <= 256 {
                    let mut peano = Atom::sym("Z");
                    for _ in 0..n {
                        peano = Atom::expr([Atom::sym("S"), peano]);
                    }
                    return peano;
                }
            }
        }
    }
    a.clone()
}

/// Per-rule-set cache for incremental relational maintenance. Keyed by the
/// `(rule-engine (r1 ...))` rule-name tuple; lets a re-run after the KB grows
/// reuse the prior closure and derive only the delta, and dedup-guards the commit
/// so a re-derivation never duplicates already-committed derived facts.
#[cfg(feature = "reducer")]
struct ClosureCache {
    /// Canonical strings of the base facts at the last materialization (the
    /// dependency set; the closure is valid for any superset of this -- monotonic).
    base_keys: std::collections::HashSet<String>,
    /// The full closure (base + derived) from the last materialization, the seed
    /// for the next incremental round.
    closure: Vec<Atom>,
    /// Canonical strings of the *derived* facts the router has already committed,
    /// so each derived fact is added to the (multiset) space exactly once.
    committed: std::collections::HashSet<String>,
    /// The per-relation epochs of the rule-set's read relations (`body_heads`),
    /// snapshotted right after the last materialization. If none has changed on a
    /// re-run, nothing the rules read mutated, so the whole gather/derive/commit is
    /// skipped (§14.13/§14.14). Sorted by head for order-stable comparison.
    dep_epochs: Vec<(String, u64)>,
}

/// The relation + truth-function names extracted from a recognized in-loop
/// truth-revision idiom (see [`TieredReducer::parse_revision`]).
#[cfg(feature = "reducer")]
struct RevisionIdiom {
    /// The base binary relation symbol carrying truth (`(EDGE a c tv)`).
    edge: String,
    /// The binary deduction truth-function name (e.g. `Truth_Deduction`).
    deduct: String,
    /// The binary revision truth-function name (e.g. `Truth_Revision`).
    revise: String,
}

/// Outcome of the Engine C relational auto-router for one bang.
#[cfg(feature = "reducer")]
enum RelMaterialize {
    /// Not a recognized `(rule-engine ...)` closure (caller falls through tiers).
    No,
    /// Structural set closure materialized in-MORK; reference confirms the bang.
    Structural,
    /// Truth-carrying belief closure materialized; the `rule-engine` bang's
    /// fixpoint result is `Empty` (no result), returned directly without a costly
    /// reference re-derivation.
    Valued,
}

/// Whether `a` mentions (as an expression head, anywhere) any of `names` -- used
/// to detect a truth value that is not yet fully reduced (still contains a
/// deduction/revision call the native evaluator failed to apply).
#[cfg(feature = "reducer")]
fn mentions_any(a: &Atom, names: &[&str]) -> bool {
    match a {
        Atom::Symbol(s) => names.contains(&s.name()),
        Atom::Expression(e) => e.children().iter().any(|c| mentions_any(c, names)),
        _ => false,
    }
}

/// Whether `a` is a pure data answer template for tabling: only variables and
/// constructor symbols (nested), with no head that is a defined predicate or a
/// stdlib-reducible op, and no grounded value -- i.e. nothing the reference would
/// reduce further. A non-pure template would let the tabling engine emit an
/// unreduced term as an answer, diverging from the oracle.
#[cfg(feature = "reducer")]
fn is_pure_answer_template(
    a: &Atom,
    defined: &std::collections::HashSet<String>,
    stdlib_heads: &std::collections::HashSet<String>,
) -> bool {
    match a {
        Atom::Variable(_) => true,
        Atom::Symbol(s) => !defined.contains(s.name()) && !stdlib_heads.contains(s.name()),
        Atom::Grounded(_) => false,
        Atom::Expression(e) => e
            .children()
            .iter()
            .all(|c| is_pure_answer_template(c, defined, stdlib_heads)),
    }
}

/// Whether `a`'s head is a whitelisted *pure* grounded combinator the backward
/// engine may evaluate via the grounded-eval callback: arithmetic/comparison only
/// (never a side-effecting or control grounded op like `add-atom`/`if`), and not
/// shadowed by a user `=` definition.
#[cfg(feature = "reducer")]
fn grounded_arith_head(head: &Atom, defined: &std::collections::HashSet<String>) -> bool {
    match op_display(head) {
        Some(op) => {
            !defined.contains(&op)
                && matches!(
                    op.as_str(),
                    "*" | "+" | "-" | "/" | "<" | ">" | "<=" | ">=" | "==" | "min" | "max"
                )
        }
        None => false,
    }
}

/// Whether `a` is admissible as an argument to a grounded combinator: a pure
/// answer template, a grounded literal (e.g. a number), or a nested whitelisted
/// grounded combinator over admissible args.
#[cfg(feature = "reducer")]
fn is_grounded_evalable(
    a: &Atom,
    defined: &std::collections::HashSet<String>,
    stdlib_heads: &std::collections::HashSet<String>,
) -> bool {
    match a {
        Atom::Grounded(_) => true,
        Atom::Expression(e) => {
            let cs = e.children();
            if !cs.is_empty() && grounded_arith_head(&cs[0], defined) {
                cs[1..].iter().all(|c| is_grounded_evalable(c, defined, stdlib_heads))
            } else {
                is_pure_answer_template(a, defined, stdlib_heads)
            }
        }
        _ => is_pure_answer_template(a, defined, stdlib_heads),
    }
}

/// Whether `a` is variable-free.
#[cfg(feature = "reducer")]
fn is_ground(a: &Atom) -> bool {
    match a {
        Atom::Variable(_) => false,
        Atom::Expression(e) => e.children().iter().all(is_ground),
        _ => true,
    }
}

/// Recognize a forward-chaining rule body:
/// `(match &self BODY (if (not_exist HEAD) (add-atom &self HEAD) Empty))` -> the
/// derivation `BODY -> HEAD` (BODY a single pattern or a `(, p1 p2 ...)`
/// conjunction). Returns `None` for anything else (the router then deopts).
#[cfg(feature = "reducer")]
fn parse_forward_rule(rhs: &Atom) -> Option<RelRule> {
    let Atom::Expression(e) = rhs else { return None };
    let cs = e.children();
    if cs.len() != 4 || op_display(&cs[0]).as_deref() != Some("match") {
        return None;
    }
    let body = &cs[2];
    let Atom::Expression(ife) = &cs[3] else { return None };
    let ic = ife.children();
    if ic.len() != 4
        || op_display(&ic[0]).as_deref() != Some("if")
        || op_display(&ic[3]).as_deref() != Some("Empty")
    {
        return None;
    }
    // (not_exist HEAD)
    let Atom::Expression(ne) = &ic[1] else { return None };
    let nec = ne.children();
    if nec.len() != 2 || op_display(&nec[0]).as_deref() != Some("not_exist") {
        return None;
    }
    let head = nec[1].clone();
    // (add-atom &self HEAD) -- the derived head must match the not_exist guard.
    let Atom::Expression(aa) = &ic[2] else { return None };
    let aac = aa.children();
    if aac.len() != 3 || op_display(&aac[0]).as_deref() != Some("add-atom") || aac[2] != head {
        return None;
    }
    // BODY: a `(, p1 p2 ...)` conjunction or a single pattern.
    let body_patterns = match body {
        Atom::Expression(be)
            if be.children().first().and_then(op_display).as_deref() == Some(",") =>
        {
            be.children()[1..].to_vec()
        }
        _ => vec![body.clone()],
    };
    if body_patterns.is_empty() {
        return None;
    }
    Some(RelRule { body: body_patterns, head })
}

/// Recognize a *truth-carrying* forward-chaining rule. Two accepted shapes, both
/// with a head `(Belief STMT TRUTH)` where `TRUTH` is a variable:
///
///   identity (lift):  (match &self BODY (if (not_exist (Belief STMT $tv))
///                            (add-atom &self (Belief STMT $tv)) Empty))
///   computed (deduce): (match &self BODY (let $t TRUTHEXPR
///                            (if (not_exist (Belief STMT $t))
///                                (add-atom &self (Belief STMT $t)) Empty)))
///
/// `TRUTHEXPR` is over the body variables (e.g. `(Truth_Deduction $tab $tbc)`).
/// Returns `None` for anything else (the router then tries structural / deopts).
#[cfg(feature = "reducer")]
fn parse_valued_rule(rhs: &Atom) -> Option<ValuedRule> {
    let Atom::Expression(e) = rhs else { return None };
    let cs = e.children();
    if cs.len() != 4 || op_display(&cs[0]).as_deref() != Some("match") {
        return None;
    }
    let body = &cs[2];
    let body_patterns = match body {
        Atom::Expression(be)
            if be.children().first().and_then(op_display).as_deref() == Some(",") =>
        {
            be.children()[1..].to_vec()
        }
        _ => vec![body.clone()],
    };
    if body_patterns.is_empty() {
        return None;
    }

    // The 4th element is either `(let $t EXPR (if ...))` or the `(if ...)` itself.
    let (truth_var, truth_expr, if_atom): (String, Atom, &Atom) = match &cs[3] {
        Atom::Expression(le) if op_display(&le.children()[0]).as_deref() == Some("let") => {
            let lc = le.children();
            if lc.len() != 4 {
                return None;
            }
            let Atom::Variable(tv) = &lc[1] else { return None };
            (tv.name().to_string(), lc[2].clone(), &lc[3])
        }
        if_atom @ Atom::Expression(_) => {
            // identity case: truth var is taken from the head below.
            (String::new(), Atom::sym("%identity%"), if_atom)
        }
        _ => return None,
    };

    // (if (not_exist HEAD) (add-atom &self HEAD) Empty), HEAD = (Belief STMT TRUTH).
    let Atom::Expression(ife) = if_atom else { return None };
    let ic = ife.children();
    if ic.len() != 4
        || op_display(&ic[0]).as_deref() != Some("if")
        || op_display(&ic[3]).as_deref() != Some("Empty")
    {
        return None;
    }
    let Atom::Expression(ne) = &ic[1] else { return None };
    let nec = ne.children();
    if nec.len() != 2 || op_display(&nec[0]).as_deref() != Some("not_exist") {
        return None;
    }
    let head = nec[1].clone();
    let Atom::Expression(aa) = &ic[2] else { return None };
    let aac = aa.children();
    if aac.len() != 3 || op_display(&aac[0]).as_deref() != Some("add-atom") || aac[2] != head {
        return None;
    }
    // Head must be `(Belief STMT TRUTH)` with TRUTH a variable.
    let Atom::Expression(he) = &head else { return None };
    let hc = he.children();
    if hc.len() != 3 || op_display(&hc[0]).as_deref() != Some("Belief") {
        return None;
    }
    let Atom::Variable(hv) = &hc[2] else { return None };
    let head_truth_var = hv.name().to_string();

    // For the identity shape, the truth var/expr is the head's truth variable.
    let (truth_var, truth_expr) = if truth_var.is_empty() {
        (head_truth_var.clone(), Atom::var(&head_truth_var))
    } else {
        // computed shape: the let var must be the head's truth slot.
        if truth_var != head_truth_var {
            return None;
        }
        (truth_var, truth_expr)
    };

    Some(ValuedRule {
        body: body_patterns,
        head,
        truth_var,
        truth_expr,
    })
}
