//! Native fine-grained equational evaluator (T4, extended with grounded
//! arithmetic + lazy `if`).
//!
//! Hyperon's reducer is quadratic on fine-grained structural recursion: every
//! step deep-clones the O(depth) sub-term (an `Atom`'s children are a `Vec`, not
//! an `Rc`) to bind/substitute, and re-queries the Space over the full term. This
//! evaluator reduces the same programs in **linear** time by:
//! - an **Rc-shared term** representation, so binding a sub-term and substituting
//!   it are O(1) pointer bumps (no deep clone);
//! - **normal-form memoization** keyed on the term's `Rc` pointer, so an
//!   already-reduced sub-term re-evaluates in O(1) (no re-traversal); and
//! - **head-indexed** rule dispatch, so rule lookup is O(1) instead of an
//!   O(term-size) Space query.
//!
//! Scope (correctness-preserving): the deterministic equational subset, now
//! including **pure grounded arithmetic/comparison** ops and a **lazy `if`**, so
//! the numeric-recursion class (e.g. `(= (down $n) (if (== $n 0) done (down (- $n
//! 1))))`) reduces natively. Anything outside the subset returns
//! [`NativeOutcome::Deopt`] and the caller falls back to the reference:
//! nondeterminism (more than one rule matching, or a grounded op yielding more
//! than one result), a query variable, an unmodeled stdlib control head (`let`,
//! `case`, `match`, `superpose`, ...), a non-allowlisted grounded op, an
//! undecidable `if` condition, a grounded runtime error, or the step budget.
//! Deopt is the correctness mechanism, so a missed case is slow, never wrong;
//! every supported case is validated against the reference by the differential
//! suite.

use std::cell::Cell;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;
use std::time::{Duration, Instant};

use hyperon_atom::gnd::bool::Bool;
use hyperon_atom::{Atom, ExecError};

/// Reduction-step budget (an infinite-loop guard): beyond this many rule
/// applications / grounded executions, deopt. The evaluator itself is iterative
/// (heap work-stacks), so there is no native recursion-depth limit -- arbitrarily
/// deep structural recursion reduces without stack overflow.
const MAX_STEPS: usize = 100_000_000;

/// Wall-clock budget for a single native `reduce` call. Native reduction is the
/// first reducer tier and pure (no effects), so exceeding this just deopts to the
/// reference -- the safety mechanism. Without it, a program whose native
/// reduction does not terminate (or churns toward `MAX_STEPS`) hangs the whole
/// bang instead of deopting; with it, native fails fast *per bang* and the
/// reference answers, so a program native cannot handle costs ~its reference time
/// plus this bound, not a multi-second churn. Generous enough that every
/// legitimate native win (linear recursion / arithmetic -- sub-100ms even in
/// debug) clears it with wide margin.
const NATIVE_DEADLINE: Duration = Duration::from_secs(1);

thread_local! {
    /// Deadline for the in-progress native `reduce` (set per call). `None` outside
    /// a `reduce`.
    static DEADLINE: Cell<Option<Instant>> = const { Cell::new(None) };
}

/// Whether the current native `reduce` has exceeded its step or wall-clock
/// budget. The wall-clock side is consulted only on a 64k-step boundary (the
/// callers mask `steps`) so `Instant::now` is amortized to negligible cost.
#[inline]
fn over_budget(steps: usize) -> bool {
    if steps > MAX_STEPS {
        return true;
    }
    if steps & 0xFFFF == 0 {
        return DEADLINE.with(|d| matches!(d.get(), Some(t) if Instant::now() >= t));
    }
    false
}

/// Grounded ops the native evaluator may execute itself: side-effect-free,
/// space-independent arithmetic / comparison / boolean ops. Matched on the
/// grounded op's `Display` name. `==` is included explicitly because its type is
/// generic (`(-> $t $t Bool)`), so a type-based purity check would reject it even
/// though it is pure. Anything not listed deopts (it might be effectful, a space
/// query, or otherwise unsafe to run or re-run off the reference path).
const PURE_OPS: &[&str] = &[
    "+", "-", "*", "/", "%", "<", ">", "<=", ">=", "==", "and", "or", "not", "xor",
];

/// Grounded ops that legitimately produce a result *multiset* (zero or many),
/// executed faithfully via their own `as_execute()` in the multiset path:
/// `superpose (a b c)` -> `[a, b, c]`. Matched as a grounded atom (identity),
/// never as a bare symbol. (`empty` is NOT here: it is a stdlib `=` rule
/// `(= (empty) Empty)`, not a grounded op, so it deopts via `CONTROL_FORMS`.)
const NONDET_OPS: &[&str] = &["superpose"];

/// Reserved interpreter forms the native evaluator special-cases by name and
/// intercepts *before* rule dispatch / call-by-value: `if` (its two `=` rules)
/// and the binding primitives `chain`/`unify`/`let` (which must bind lazily). A
/// user `=` rule over any of these makes `compile` return `None` (whole-program
/// deopt), so the special-casing can never override a user redefinition -- the
/// soundness guard for a language with no reserved words. (`cons-atom`/
/// `decons-atom`/`car-atom`/`cdr-atom` are NOT here: they are handled in
/// call-by-value position *after* rule dispatch, so a user redefinition wins
/// naturally. `collapse` is NOT modeled.)
const RESERVED_FORMS: &[&str] = &["if", "chain", "unify", "let"];

/// Symbol heads the evaluator does **not** model but that the reference *does*
/// reduce -- minimal-MeTTa primitives and corelib library functions (whose `=`
/// rules live in the imported corelib and are therefore not in the per-program
/// `stdlib_heads` set). Native must **deopt** on these rather than mistake them
/// for inert constructors (the bug that returned unreduced `(case ...)` /
/// `(empty)` / partially-applied library calls). Deopting is always sound: the
/// reference reduces them identically, and a user `=` rule for any of these is
/// applied first (rule dispatch precedes this check). `if`/`superpose` are
/// intentionally absent (modeled / grounded-faithful).
const CONTROL_FORMS: &[&str] = &[
    // minimal-MeTTa interpreter primitives
    "chain", "unify", "function", "return", "eval", "evalc", "metta", "interpret",
    "sealed", "quote", "unquote", "cons-atom", "decons-atom", "collapse-bind",
    "superpose-bind", "id", "noeval", "atom-subst", "noreduce-eq", "nop",
    // control / binding forms
    "let", "let*", "case", "switch", "switch-minimal", "switch-internal",
    "if-decons-expr", "if-error", "if-unify", "if-equal", "return-on-error",
    // collapse / empty are stdlib rules (ordering / Empty semantics we don't model)
    "collapse", "empty",
    // nondeterministic set ops (collapse/superpose-based, order-sensitive)
    "unique", "union", "intersection", "subtraction",
    // list / atom library functions (chain/unify/decons-based)
    "car-atom", "cdr-atom", "map-atom", "foldl-atom", "filter-atom", "for-each-in-atom",
    "add-reduct", "add-reducts", "add-atoms", "first-from-pair",
    // type / doc / assertion / state library functions
    "is-function", "type-cast", "match-types", "match-type-or", "new-state",
    "assert", "assertIncludes", "assertEqual", "assertEqualMsg", "assertAlphaEqual",
    "assertAlphaEqualMsg", "assertEqualToResult", "assertEqualToResultMsg",
    "assertAlphaEqualToResult", "assertAlphaEqualToResultMsg",
    "get-doc", "get-doc-single-atom", "get-doc-function", "get-doc-atom",
    "get-doc-params", "undefined-doc-function-type",
    "help!", "help-internal!", "help-space!", "help-param!",
];

/// Recursion-depth guard for the nondeterministic (recursive) multiset path.
/// Deterministic deep recursion stays on the iterative `eval` fast path, so this
/// only bounds nondeterministic programs; beyond it, deopt cleanly (rather than
/// risk a native stack overflow -- each logical level nests several frames).
const MAX_MULTI_DEPTH: usize = 512;

/// Result-set size guard (deopt on a nondeterministic blow-up).
const MAX_MULTI_RESULTS: usize = 1_000_000;

/// An Rc-shared term: cloning and sub-term extraction are O(1) pointer bumps.
#[derive(Clone)]
enum Term {
    Sym(Rc<str>),
    /// A grounded atom (a value like `5`/`True`, or an operation like `+`/`==`).
    Gnd(Rc<Atom>),
    App(Rc<Vec<Term>>),
    /// A rule-local variable (dense index), introduced by a binding form's RHS
    /// (`let`/`chain`/`unify`) and bound *during* evaluation by that form. It only
    /// exists transiently inside a binding scope; a `Var` that survives to a result
    /// is outside the supported subset and forces a deopt.
    Var(usize),
}

/// A rule pattern (variables are dense slot indices within one rule).
#[derive(Clone)]
enum Pat {
    Var(usize),
    Sym(Rc<str>),
    /// A grounded literal in a rule (e.g. the `0`/`1` in an arithmetic rule).
    Gnd(Atom),
    App(Vec<Pat>),
}

/// Outcome of a native reduction.
pub enum NativeOutcome {
    /// Reduced to this result multiset entirely in the native evaluator.
    Reduced(Vec<Atom>),
    /// Outside the supported subset; the caller must use the reference.
    Deopt,
}

struct Rule {
    lhs: Pat,
    rhs: Pat,
    nvars: usize,
    /// Number of variables bound by the LHS. Variables with index `>= lhs_vars`
    /// are RHS-introduced (by a binding form) and become `Term::Var` on
    /// substitution, to be bound during evaluation.
    lhs_vars: usize,
}

/// A compiled, head-indexed set of equational rules.
pub struct NativeEvaluator {
    rules: HashMap<String, Vec<Rule>>,
    /// Symbol heads the stdlib reduces via `=` rules that this evaluator does
    /// *not* model (e.g. `let`/`case`/`match`). Encountering one at a redex forces
    /// a deopt rather than mistaking it for an inert constructor.
    stdlib_heads: HashSet<String>,
    /// Whether the program can produce more than one result (a head with `>1`
    /// rule, or a rule that uses a nondeterministic op). Such programs use the
    /// recursive multiset path; purely deterministic programs use the iterative
    /// fast path, preserving the T4 linear/stack-safe guarantees.
    nondeterministic: bool,
}

impl NativeEvaluator {
    /// Compile `(lhs, rhs)` equations, head-indexed by the LHS's leading symbol.
    /// `stdlib_heads` is the set of stdlib-reducible symbol heads (so unmodeled
    /// stdlib functions deopt instead of being treated as constructors).
    ///
    /// Returns `None` if any equation is not a `(head ...)` rule with a symbol
    /// head -- such programs are not in the supported subset. Grounded literals
    /// in rules are now supported (they become grounded patterns).
    pub fn compile(equations: &[(Atom, Atom)], stdlib_heads: HashSet<String>) -> Option<Self> {
        let mut rules: HashMap<String, Vec<Rule>> = HashMap::new();
        for (lhs, rhs) in equations {
            let mut vars = HashMap::new();
            let lp = atom_to_pat(lhs, &mut vars)?;
            let lhs_vars = vars.len();
            let rp = atom_to_pat(rhs, &mut vars)?;
            // RHS variables not bound by the LHS are acceptable only when a *modeled*
            // binding form (`let`/`chain`/`unify`) introduces them; on substitution
            // they become `Term::Var` and are bound during evaluation. If an
            // RHS-local var is introduced by an *unmodeled* construct (e.g. a
            // `match` pattern, as in a forward-chaining rule), native cannot bind it
            // and would mistake the surrounding unmodeled head for a constructor --
            // so refuse to build (whole-program deopt to the reference). They are
            // tracked via `lhs_vars` so `eval_multi` (no binding) can refuse them too.
            if vars.len() > lhs_vars && !rhs_local_vars_bound(&rp, lhs_vars) {
                return None;
            }
            let head = match &lp {
                Pat::App(ps) => match ps.first() {
                    Some(Pat::Sym(s)) => s.to_string(),
                    _ => return None,
                },
                _ => return None,
            };
            // Soundness guard: a user rule over a reserved interpreter form
            // (`if`/`collapse`) means our special-casing would diverge from the
            // user's intent -> refuse to build native (whole-program deopt).
            if RESERVED_FORMS.contains(&head.as_str()) {
                return None;
            }
            rules.entry(head).or_default().push(Rule {
                lhs: lp,
                rhs: rp,
                nvars: vars.len(),
                lhs_vars,
            });
        }
        // A program is nondeterministic if it uses a nondeterministic op, or if
        // some head has two rules whose LHS patterns can match the same term
        // (overlap). Multiple *non-overlapping* clauses (e.g. `(count Z)` and
        // `(count (S $n))`) are deterministic and stay on the fast path -- this is
        // essential: routing deterministic deep recursion to the recursive
        // multiset path would overflow the stack.
        let nondeterministic = rules.values().any(|rs| has_overlap(rs))
            || rules
                .values()
                .flatten()
                .any(|r| pat_uses_nondet(&r.lhs) || pat_uses_nondet(&r.rhs));
        Some(Self {
            rules,
            stdlib_heads,
            nondeterministic,
        })
    }

    /// Reduce a `bang` expression to its result multiset natively, or deopt.
    /// Deterministic programs use the iterative fast path (`eval`); programs that
    /// can branch use the recursive multiset path (`eval_multi`).
    pub fn reduce(&self, bang: &Atom) -> NativeOutcome {
        // Arm the per-call wall-clock budget; cleared on every return path so it
        // never leaks into a later call on this thread.
        DEADLINE.with(|d| d.set(Some(Instant::now() + NATIVE_DEADLINE)));
        let outcome = self.reduce_inner(bang);
        DEADLINE.with(|d| d.set(None));
        outcome
    }

    fn reduce_inner(&self, bang: &Atom) -> NativeOutcome {
        let Some(term) = atom_to_term(bang) else {
            return NativeOutcome::Deopt; // variable in the query
        };
        let results: Vec<Atom> = if self.nondeterministic || term_uses_nondet(&term) {
            let mut steps = 0usize;
            match self.eval_multi(&term, 0, &mut steps) {
                Ok(results) => results.iter().map(term_to_atom).collect(),
                Err(()) => return NativeOutcome::Deopt,
            }
        } else {
            match self.eval(&term) {
                // A result that still contains an unbound rule-local variable is
                // not a closed normal form (a binding form did not fully resolve)
                // -> deopt rather than emit a `$<unbound>` placeholder.
                Ok(result) if term_has_var(&result) => return NativeOutcome::Deopt,
                Ok(result) => vec![term_to_atom(&result)],
                Err(()) => return NativeOutcome::Deopt,
            }
        };
        // `Empty` is MeTTa's no-result sentinel: the reference *eliminates* it from
        // the result multiset, while native carries it as a plain symbol. Rather
        // than model that elimination (and its interaction with multiplicity),
        // deopt whenever a result would be `Empty`. Sound -- the reference reduces
        // such programs correctly -- and it fixes over-production on overlapping
        // rules whose fall-through clause returns `Empty` (e.g. `sea_fence`).
        if results.iter().any(is_empty_sentinel) {
            return NativeOutcome::Deopt;
        }
        NativeOutcome::Reduced(results)
    }

    /// Iteratively normalize `root` to normal form (heap work-stacks, no native
    /// recursion). `Err(())` signals deopt. A `nf` set memoizes normal-form `Rc`
    /// pointers so an already-reduced sub-term costs O(1) -- this is what makes
    /// structural recursion linear.
    fn eval(&self, root: &Term) -> Result<Term, ()> {
        enum Job {
            /// Normalize this term (push its result onto `vals`).
            Eval(Term),
            /// Children of this App are now normalized on `vals`; rebuild + reduce.
            Build(Term),
            /// The condition of an `if` is now on `vals`; pick + normalize a branch.
            IfBranch { then_br: Term, else_br: Term },
            /// A `chain`'s value is now on `vals`; bind it to `var` and normalize
            /// the template.
            ChainBind { var: usize, templ: Term },
        }
        let mut nf: HashSet<usize> = HashSet::new();
        // Pin every NF-marked App's `Rc` so its address cannot be freed and reused
        // during this evaluation. Without this, the `Rc`-pointer-keyed `nf` memo is
        // an ABA hazard: a dropped sub-term's address can be reused by a later
        // allocation, and a stale entry would wrongly mark a fresh term as already
        // normal (returning it unreduced). Bounded by the result size.
        let mut nf_pin: Vec<Rc<Vec<Term>>> = Vec::new();
        let mut jobs: Vec<Job> = vec![Job::Eval(root.clone())];
        let mut vals: Vec<Term> = Vec::new();
        let mut steps = 0usize;

        while let Some(job) = jobs.pop() {
            match job {
                Job::Eval(t) => match &t {
                    // A bare rule-local variable is inert here (it appears as a
                    // child during call-by-value before its binding form resolves
                    // it). A `Var` that survives to the final result is caught by
                    // `term_has_var` in `reduce_inner` -> deopt.
                    Term::Sym(_) | Term::Gnd(_) | Term::Var(_) => vals.push(t),
                    Term::App(kids) => {
                        if nf.contains(&(Rc::as_ptr(kids) as usize)) {
                            vals.push(t); // already normal -> O(1)
                        } else if self.is_lazy_if(&t) {
                            // Lazy control: evaluate ONLY the condition, then pick a
                            // branch. (Call-by-value would evaluate both branches and
                            // a recursive else-branch would loop forever.)
                            jobs.push(Job::IfBranch {
                                then_br: kids[2].clone(),
                                else_br: kids[3].clone(),
                            });
                            jobs.push(Job::Eval(kids[1].clone()));
                        } else if let Some(act) = binding_action(kids) {
                            // Lazy minimal-MeTTa binding primitive (chain/unify/let):
                            // it must bind before evaluating its body, so it is
                            // intercepted before call-by-value. Guarded reserved, so
                            // a user redefinition deopts the whole program.
                            match act {
                                BindAct::Chain { var, val, templ } => {
                                    jobs.push(Job::ChainBind { var, templ });
                                    jobs.push(Job::Eval(val));
                                }
                                BindAct::Eval(next) => jobs.push(Job::Eval(next)),
                                BindAct::Deopt => return Err(()),
                            }
                        } else {
                            // Call-by-value: evaluate children first, then rebuild.
                            jobs.push(Job::Build(t.clone()));
                            for k in kids.iter().rev() {
                                jobs.push(Job::Eval(k.clone()));
                            }
                        }
                    }
                },
                Job::IfBranch { then_br, else_br } => {
                    let cond = vals.pop().ok_or(())?;
                    match bool_of(&cond) {
                        Some(true) => jobs.push(Job::Eval(then_br)),
                        Some(false) => jobs.push(Job::Eval(else_br)),
                        None => return Err(()), // undecidable condition -> deopt
                    }
                }
                Job::ChainBind { var, templ } => {
                    // The chain's value is reduced; bind it and normalize the body.
                    let r = vals.pop().ok_or(())?;
                    let mut map = HashMap::new();
                    map.insert(var, r);
                    jobs.push(Job::Eval(subst_vars(&templ, &map)));
                }
                Job::Build(orig) => {
                    let Term::App(orig_kids) = &orig else { unreachable!() };
                    let n = orig_kids.len();
                    let children: Vec<Term> = vals.split_off(vals.len() - n);
                    // Reuse the original `Rc` when nothing changed, so the NF memo
                    // stays keyed consistently across substitution.
                    let changed = children
                        .iter()
                        .zip(orig_kids.iter())
                        .any(|(a, b)| !same(a, b));
                    let app = if changed {
                        Term::App(Rc::new(children))
                    } else {
                        orig.clone()
                    };

                    // (a) Apply a user rule at a symbol head, if any.
                    let mut applied: Option<Term> = None;
                    if let Some(h) = head_sym(&app) {
                        if let Some(rs) = self.rules.get(h) {
                            for r in rs {
                                let mut binds: Vec<Option<Term>> = vec![None; r.nvars];
                                if pat_match(&r.lhs, &app, &mut binds) {
                                    if applied.is_some() {
                                        return Err(()); // >1 rule -> nondeterministic
                                    }
                                    applied = Some(subst(&r.rhs, &binds));
                                }
                            }
                        }
                    }
                    if let Some(rhs) = applied {
                        steps += 1;
                        if over_budget(steps) {
                            return Err(());
                        }
                        jobs.push(Job::Eval(rhs));
                        continue;
                    }

                    // (b) Execute a pure grounded op at a grounded head.
                    if let Term::App(k) = &app {
                        if let Some(Term::Gnd(op)) = k.first() {
                            match self.exec_grounded(op, &k[1..]) {
                                GndStep::Reduced(result) => {
                                    steps += 1;
                                    if over_budget(steps) {
                                        return Err(());
                                    }
                                    jobs.push(Job::Eval(result));
                                    continue;
                                }
                                GndStep::NotReducible => {
                                    if nf.insert(Rc::as_ptr(k) as usize) {
                                        nf_pin.push(Rc::clone(k));
                                    }
                                    vals.push(app);
                                    continue;
                                }
                                GndStep::Deopt => return Err(()),
                            }
                        }
                    }

                    // (b2) Structural list primitives over (call-by-value)
                    //      evaluated args: car/cdr/cons/decons-atom. Reached only
                    //      when no user rule matched (step (a) runs first), so a
                    //      user redefinition still wins.
                    match exec_structural(&app) {
                        StructStep::Reduced(result) => {
                            steps += 1;
                            if over_budget(steps) {
                                return Err(());
                            }
                            jobs.push(Job::Eval(result));
                            continue;
                        }
                        // Malformed (e.g. car-atom of a non-expression): defer to
                        // the reference for the exact `(Error ...)` atom.
                        StructStep::Deopt => return Err(()),
                        StructStep::NotApplicable => {}
                    }

                    // (c) An unmodeled stdlib function head or minimal-MeTTa/
                    //     control form must deopt (not be mistaken for an inert
                    //     constructor).
                    if let Some(h) = head_sym(&app) {
                        if self.stdlib_heads.contains(h) || is_control_form(h) {
                            return Err(());
                        }
                    }

                    // (d) Otherwise a constructor / unreducible head: normal form.
                    if let Term::App(k) = &app {
                        if nf.insert(Rc::as_ptr(k) as usize) {
                            nf_pin.push(Rc::clone(k));
                        }
                    }
                    vals.push(app);
                }
            }
        }
        vals.pop().ok_or(())
    }

    /// Recursive multiset evaluation: returns the full result multiset of `term`
    /// (multiplicity preserved). Used for nondeterministic programs; depth- and
    /// result-bounded (deopt on a blow-up). Recursion depth is bounded by
    /// [`MAX_MULTI_DEPTH`]; deep *deterministic* recursion never reaches here (it
    /// stays on `eval`).
    ///
    /// Note: no `Rc`-pointer memoization here. Intermediate terms are created and
    /// dropped as the recursion unwinds, so a freed `Rc` address can be reused by
    /// a later allocation -- memoizing by pointer would be an ABA hazard that
    /// corrupts multiplicity. The multiset path serves shallow nondeterministic
    /// programs, where recomputation is cheap.
    fn eval_multi(&self, term: &Term, depth: usize, steps: &mut usize) -> Result<Vec<Term>, ()> {
        if depth > MAX_MULTI_DEPTH {
            return Err(());
        }
        let kids = match term {
            Term::Sym(_) | Term::Gnd(_) => return Ok(vec![term.clone()]),
            // The multiset path does not model binding forms, so a rule-local
            // variable cannot be resolved here -> deopt.
            Term::Var(_) => return Err(()),
            Term::App(kids) => kids,
        };

        // Reserved control form: lazy `if` (the one form we reproduce exactly).
        // Guarded: `compile` refuses a user rule over `if`, so this never
        // overrides user intent.
        if let Some(name) = head_name(term) {
            if name == "if" && kids.len() == 4 {
                let conds = self.eval_multi(&kids[1], depth + 1, steps)?;
                let mut out = Vec::new();
                for c in &conds {
                    let branch = match bool_of(c) {
                        Some(true) => &kids[2],
                        Some(false) => &kids[3],
                        None => return Err(()),
                    };
                    out.extend(self.eval_multi(branch, depth + 1, steps)?);
                    if out.len() > MAX_MULTI_RESULTS {
                        return Err(());
                    }
                }
                return Ok(out);
            }
        }

        // Call-by-value: evaluate children to result-sets, cartesian-product them.
        let mut child_sets: Vec<Vec<Term>> = Vec::with_capacity(kids.len());
        for k in kids.iter() {
            child_sets.push(self.eval_multi(k, depth + 1, steps)?);
        }
        let combos = cartesian(&child_sets, MAX_MULTI_RESULTS)?;

        let mut out: Vec<Term> = Vec::new();
        for combo in combos {
            let app = Term::App(Rc::new(combo));
            self.redex_multi(&app, depth, steps, &mut out)?;
            if out.len() > MAX_MULTI_RESULTS {
                return Err(());
            }
        }
        Ok(out)
    }

    /// Reduce one fully-evaluated application `app` one step in the multiset
    /// world, appending its result multiset to `out`.
    fn redex_multi(
        &self,
        app: &Term,
        depth: usize,
        steps: &mut usize,
        out: &mut Vec<Term>,
    ) -> Result<(), ()> {
        // (a) User rules: union of *all* matching rules (multiplicity preserved).
        if let Some(h) = head_sym(app) {
            if let Some(rs) = self.rules.get(h) {
                let mut matched = false;
                for r in rs {
                    // The multiset path does not model binding forms, so a rule
                    // whose RHS introduces local variables (a `let`/`chain`/`unify`
                    // body) cannot be reduced here -> deopt.
                    if r.nvars > r.lhs_vars {
                        return Err(());
                    }
                    let mut binds: Vec<Option<Term>> = vec![None; r.nvars];
                    if pat_match(&r.lhs, app, &mut binds) {
                        matched = true;
                        *steps += 1;
                        if over_budget(*steps) {
                            return Err(());
                        }
                        let rhs = subst(&r.rhs, &binds);
                        out.extend(self.eval_multi(&rhs, depth + 1, steps)?);
                    }
                }
                if matched {
                    return Ok(());
                }
            }
        }
        // (b) Grounded op executed faithfully: 0 (empty) / 1 (pure) / N (superpose).
        if let Term::App(k) = app {
            if let Some(Term::Gnd(op)) = k.first() {
                match self.exec_grounded_multi(op, &k[1..]) {
                    GndMulti::Reduced(results) => {
                        *steps += 1;
                        if over_budget(*steps) {
                            return Err(());
                        }
                        for v in results {
                            let t = atom_to_term(&v).ok_or(())?;
                            out.extend(self.eval_multi(&t, depth + 1, steps)?);
                        }
                        return Ok(());
                    }
                    GndMulti::NotReducible => {
                        out.push(app.clone());
                        return Ok(());
                    }
                    GndMulti::Deopt => return Err(()),
                }
            }
        }
        // (c) Unmodeled stdlib function head or minimal-MeTTa/control form -> deopt.
        if let Some(h) = head_sym(app) {
            if self.stdlib_heads.contains(h) || is_control_form(h) {
                return Err(());
            }
        }
        // (d) Constructor / unreducible head: a normal form.
        out.push(app.clone());
        Ok(())
    }

    /// Execute a grounded op faithfully in the multiset world: pure or
    /// nondeterministic (`superpose`/`empty`) ops only; anything else deopts.
    fn exec_grounded_multi(&self, op: &Atom, args: &[Term]) -> GndMulti {
        if !(is_pure_op(op) || is_nondet_op(op)) {
            return GndMulti::Deopt;
        }
        let Atom::Grounded(g) = op else {
            return GndMulti::Deopt;
        };
        let Some(exec) = g.as_grounded().as_execute() else {
            return GndMulti::Deopt;
        };
        let arg_atoms: Vec<Atom> = args.iter().map(term_to_atom).collect();
        match exec.execute(&arg_atoms) {
            // 0 / 1 / N results are all faithful in the multiset world.
            Ok(results) => GndMulti::Reduced(results),
            Err(ExecError::NoReduce) | Err(ExecError::IncorrectArgument) => GndMulti::NotReducible,
            Err(ExecError::Runtime(_)) => GndMulti::Deopt,
        }
    }

    /// Whether `term` is a lazy `if` we intercept: head symbol `if`, three args,
    /// and `if` is not a user-defined head (a user `if` would have deopted the
    /// whole program at build time via the stdlib-collision check).
    fn is_lazy_if(&self, term: &Term) -> bool {
        if self.rules.contains_key("if") {
            return false;
        }
        matches!(term, Term::App(kids) if kids.len() == 4 && matches!(kids.first(), Some(Term::Sym(s)) if &**s == "if"))
    }

    /// Try to execute a grounded op over already-normalized args.
    fn exec_grounded(&self, op: &Atom, args: &[Term]) -> GndStep {
        if !is_pure_op(op) {
            return GndStep::Deopt;
        }
        let Atom::Grounded(g) = op else {
            return GndStep::Deopt;
        };
        let Some(exec) = g.as_grounded().as_execute() else {
            return GndStep::Deopt;
        };
        let arg_atoms: Vec<Atom> = args.iter().map(term_to_atom).collect();
        match exec.execute(&arg_atoms) {
            Ok(mut results) if results.len() == 1 => {
                let v = results.pop().unwrap();
                match atom_to_term(&v) {
                    Some(t) => GndStep::Reduced(t),
                    None => GndStep::Deopt, // a variable in a grounded result: out of subset
                }
            }
            // Zero or many results is nondeterminism / emptiness -> out of subset.
            Ok(_) => GndStep::Deopt,
            // The op declined to reduce: the application stays as itself.
            Err(ExecError::NoReduce) | Err(ExecError::IncorrectArgument) => GndStep::NotReducible,
            // A runtime error: defer to the reference so it produces the exact
            // `(Error ...)` atom Hyperon would.
            Err(ExecError::Runtime(_)) => GndStep::Deopt,
        }
    }
}

/// A lazy binding-primitive action recognized at a redex.
enum BindAct {
    /// `(chain val var templ)`: evaluate `val`, bind `var`, then evaluate `templ`.
    Chain { var: usize, val: Term, templ: Term },
    /// Continue by evaluating this term (a `let` rewritten to `unify`, or a
    /// `unify` branch after matching).
    Eval(Term),
    /// Malformed / outside the supported subset -> deopt.
    Deopt,
}

/// Recognize and begin a lazy minimal-MeTTa binding primitive at an application:
/// `chain` (evaluate-then-bind), `unify` (4-arg structural match-then-branch), and
/// `let` (sugar for `unify`). Returns `None` for any other head/arity (handled by
/// the normal call-by-value path). These heads are reserved (a user redefinition
/// deopts the whole program at compile time), so intercepting them by name is
/// sound.
fn binding_action(kids: &[Term]) -> Option<BindAct> {
    let Some(Term::Sym(head)) = kids.first() else { return None };
    match (&**head, kids.len()) {
        // (chain <val> <var> <templ>): the binder must be a rule-local variable.
        ("chain", 4) => match &kids[2] {
            Term::Var(i) => Some(BindAct::Chain {
                var: *i,
                val: kids[1].clone(),
                templ: kids[3].clone(),
            }),
            _ => Some(BindAct::Deopt),
        },
        // (unify <a> <b> <then> <else>): symmetric structural unification; on a
        // match, substitute the MGU into <then>, else evaluate <else>. The atom is
        // NOT pre-evaluated (matches the minimal-MeTTa primitive), which is what
        // makes `let` bind its value lazily.
        ("unify", 5) => {
            let mut map = HashMap::new();
            match unify_terms(&kids[1], &kids[2], &mut map) {
                UnifyResult::Unified => Some(BindAct::Eval(subst_vars(&kids[3], &map))),
                UnifyResult::NoMatch => Some(BindAct::Eval(kids[4].clone())),
                UnifyResult::Deopt => Some(BindAct::Deopt),
            }
        }
        // (let <pattern> <atom> <templ>) == (unify <atom> <pattern> <templ> Empty).
        ("let", 4) => Some(BindAct::Eval(Term::App(Rc::new(vec![
            Term::Sym(Rc::from("unify")),
            kids[2].clone(),
            kids[1].clone(),
            kids[3].clone(),
            Term::Sym(Rc::from("Empty")),
        ])))),
        _ => None,
    }
}

/// Result of attempting a structural list primitive at a redex.
enum StructStep {
    /// Replace the application with this (to be normalized).
    Reduced(Term),
    /// A structural primitive applied to a malformed argument -> deopt so the
    /// reference produces the exact `(Error ...)` atom.
    Deopt,
    /// Not a structural primitive.
    NotApplicable,
}

/// Execute the minimal-MeTTa structural list primitives over a normalized
/// application: `car-atom`/`cdr-atom`/`cons-atom`/`decons-atom`. These are
/// deterministic, variable-free, and match the reference's structural semantics
/// exactly; a malformed argument (e.g. `car-atom` of a non-expression) deopts.
fn exec_structural(app: &Term) -> StructStep {
    let Term::App(kids) = app else { return StructStep::NotApplicable };
    let Some(Term::Sym(head)) = kids.first() else { return StructStep::NotApplicable };
    match (&**head, kids.len()) {
        // (car-atom (a b ...)) -> a
        ("car-atom", 2) => match &kids[1] {
            Term::App(e) if !e.is_empty() => StructStep::Reduced(e[0].clone()),
            _ => StructStep::Deopt,
        },
        // (cdr-atom (a b ...)) -> (b ...)
        ("cdr-atom", 2) => match &kids[1] {
            Term::App(e) if !e.is_empty() => {
                StructStep::Reduced(Term::App(Rc::new(e[1..].to_vec())))
            }
            _ => StructStep::Deopt,
        },
        // (decons-atom (a b ...)) -> (a (b ...))
        ("decons-atom", 2) => match &kids[1] {
            Term::App(e) if !e.is_empty() => {
                let tail = Term::App(Rc::new(e[1..].to_vec()));
                StructStep::Reduced(Term::App(Rc::new(vec![e[0].clone(), tail])))
            }
            _ => StructStep::Deopt,
        },
        // (cons-atom h (a b ...)) -> (h a b ...)
        ("cons-atom", 3) => match &kids[2] {
            Term::App(tail) => {
                let mut v = Vec::with_capacity(tail.len() + 1);
                v.push(kids[1].clone());
                v.extend(tail.iter().cloned());
                StructStep::Reduced(Term::App(Rc::new(v)))
            }
            _ => StructStep::Deopt,
        },
        _ => StructStep::NotApplicable,
    }
}

/// Result of attempting a grounded execution at a redex.
enum GndStep {
    /// Replace the application with this (to be normalized).
    Reduced(Term),
    /// The op declined; the application is its own normal form.
    NotReducible,
    /// Out of the supported subset; deopt.
    Deopt,
}

/// Result of a grounded execution in the multiset world (0/1/N results).
enum GndMulti {
    Reduced(Vec<Atom>),
    NotReducible,
    Deopt,
}

/// Cartesian product of child result-sets. An empty child set yields an empty
/// product (a sub-expression with no results -> the application has none, i.e.
/// `empty` propagates). Deopt if the product would exceed `max`.
fn cartesian(sets: &[Vec<Term>], max: usize) -> Result<Vec<Vec<Term>>, ()> {
    let mut combos: Vec<Vec<Term>> = vec![Vec::new()];
    for set in sets {
        if set.is_empty() {
            return Ok(Vec::new());
        }
        let mut next: Vec<Vec<Term>> = Vec::new();
        for c in &combos {
            for s in set {
                let mut nc = c.clone();
                nc.push(s.clone());
                next.push(nc);
                if next.len() > max {
                    return Err(());
                }
            }
        }
        combos = next;
    }
    Ok(combos)
}

/// The head's name whether it is a symbol or a grounded op (by `Display`). Used
/// only to recognize reserved forms (`if`/`collapse`), which are guarded against
/// user redefinition.
fn head_name(term: &Term) -> Option<String> {
    match term {
        Term::App(kids) => match kids.first() {
            Some(Term::Sym(s)) => Some(s.to_string()),
            Some(Term::Gnd(a)) => Some(a.to_string()),
            _ => None,
        },
        _ => None,
    }
}

/// Whether `name` is a minimal-MeTTa / control form the evaluator does not model
/// (so it must deopt). See [`CONTROL_FORMS`].
fn is_control_form(name: &str) -> bool {
    CONTROL_FORMS.contains(&name)
}

/// Whether `op` is a grounded nondeterministic op (`superpose`/`empty`), matched
/// as a grounded atom (identity), never as a bare symbol.
fn is_nondet_op(op: &Atom) -> bool {
    matches!(op, Atom::Grounded(_)) && NONDET_OPS.contains(&op.to_string().as_str())
}

/// Whether any two rules of a head have overlapping LHS patterns (can match the
/// same term) -- the precise nondeterminism signal. Non-overlapping clauses
/// (distinct constructors) are deterministic and stay on the fast path.
fn has_overlap(rules: &[Rule]) -> bool {
    for i in 0..rules.len() {
        for j in (i + 1)..rules.len() {
            if pats_overlap(&rules[i].lhs, &rules[j].lhs) {
                return true;
            }
        }
    }
    false
}

/// Whether two patterns can match a common term (structural unifiability; a
/// variable matches anything).
fn pats_overlap(a: &Pat, b: &Pat) -> bool {
    match (a, b) {
        (Pat::Var(_), _) | (_, Pat::Var(_)) => true,
        (Pat::Sym(x), Pat::Sym(y)) => x == y,
        (Pat::Gnd(x), Pat::Gnd(y)) => x == y,
        (Pat::App(xs), Pat::App(ys)) => {
            xs.len() == ys.len() && xs.iter().zip(ys.iter()).all(|(p, q)| pats_overlap(p, q))
        }
        _ => false,
    }
}

/// Whether a rule pattern uses a nondeterministic op (so the program must use
/// the multiset path even if every head has a single rule).
fn pat_uses_nondet(p: &Pat) -> bool {
    match p {
        Pat::Var(_) => false,
        Pat::Sym(s) => matches!(&**s, "collapse" | "superpose" | "empty"),
        Pat::Gnd(a) => matches!(a.to_string().as_str(), "superpose" | "empty"),
        Pat::App(ps) => ps.iter().any(pat_uses_nondet),
    }
}

/// Whether a query term uses a nondeterministic op (so a deterministic-ruled
/// program with e.g. `!(superpose ...)` still routes to the multiset path).
fn term_uses_nondet(t: &Term) -> bool {
    match t {
        Term::Sym(s) => matches!(&**s, "collapse" | "superpose" | "empty"),
        Term::Gnd(a) => matches!(a.to_string().as_str(), "superpose" | "empty"),
        Term::App(kids) => kids.iter().any(term_uses_nondet),
        Term::Var(_) => false,
    }
}

/// Whether `term` contains an unbound rule-local variable (a `Term::Var`). Such a
/// term is not a closed normal form, so a result containing one forces a deopt.
fn term_has_var(t: &Term) -> bool {
    match t {
        Term::Var(_) => true,
        Term::App(kids) => kids.iter().any(term_has_var),
        _ => false,
    }
}

/// Whether `op` is a grounded op the native evaluator may execute (the pure
/// allowlist). Matched on the grounded op's `Display` name.
fn is_pure_op(op: &Atom) -> bool {
    matches!(op, Atom::Grounded(_)) && PURE_OPS.contains(&op.to_string().as_str())
}

/// Interpret a normalized term as a boolean: grounded `Bool`, or the symbols
/// `True`/`False` (the forms an `if` condition can reduce to). `None` otherwise.
fn bool_of(term: &Term) -> Option<bool> {
    match term {
        Term::Gnd(a) => Bool::from_atom(a).map(|b| b.0),
        Term::Sym(s) => match &**s {
            "True" => Some(true),
            "False" => Some(false),
            _ => None,
        },
        _ => None,
    }
}

/// MeTTa's no-result sentinel symbol.
fn is_empty_sentinel(a: &Atom) -> bool {
    matches!(a, Atom::Symbol(s) if s.name() == "Empty")
}

/// The reference-reducible head names native does not treat as inert
/// constructors: minimal-MeTTa control forms, corelib library functions, the
/// modeled `if`, and grounded set-ops. The tiered reducer uses this to validate
/// that a compiled-MORK result is a genuine normal form -- if a result still
/// contains one of these heads, the compiled tier stopped early and must deopt.
pub fn reference_reducible_heads() -> impl Iterator<Item = &'static str> {
    CONTROL_FORMS
        .iter()
        .chain(RESERVED_FORMS.iter())
        .chain(NONDET_OPS.iter())
        .copied()
}

/// The leading symbol of an application, if any.
fn head_sym(term: &Term) -> Option<&str> {
    match term {
        Term::App(kids) => match kids.first() {
            Some(Term::Sym(s)) => Some(s),
            _ => None,
        },
        _ => None,
    }
}

/// Cheap "unchanged" check: same `Rc` (or equal symbol/grounded value).
fn same(a: &Term, b: &Term) -> bool {
    match (a, b) {
        (Term::Sym(x), Term::Sym(y)) => Rc::ptr_eq(x, y) || x == y,
        (Term::Gnd(x), Term::Gnd(y)) => Rc::ptr_eq(x, y) || x == y,
        (Term::App(x), Term::App(y)) => Rc::ptr_eq(x, y),
        _ => false,
    }
}

/// Structural term equality (for repeated-variable consistency), with an `Rc`
/// fast path.
fn term_eq(a: &Term, b: &Term) -> bool {
    match (a, b) {
        (Term::Sym(x), Term::Sym(y)) => x == y,
        (Term::Gnd(x), Term::Gnd(y)) => x == y,
        (Term::Var(x), Term::Var(y)) => x == y,
        (Term::App(x), Term::App(y)) => {
            Rc::ptr_eq(x, y) || (x.len() == y.len() && x.iter().zip(y.iter()).all(|(p, q)| term_eq(p, q)))
        }
        _ => false,
    }
}

fn pat_match(pat: &Pat, term: &Term, binds: &mut [Option<Term>]) -> bool {
    match (pat, term) {
        (Pat::Var(i), t) => match &binds[*i] {
            Some(prev) => term_eq(prev, t), // repeated variable: must be consistent
            None => {
                binds[*i] = Some(t.clone()); // O(1) Rc bump
                true
            }
        },
        (Pat::Sym(a), Term::Sym(b)) => a == b,
        (Pat::Gnd(a), Term::Gnd(b)) => a == &**b, // grounded equality (e.g. Number/Bool)
        (Pat::App(ps), Term::App(ts)) => {
            ps.len() == ts.len()
                && ps.iter().zip(ts.iter()).all(|(p, t)| pat_match(p, t, binds))
        }
        _ => false,
    }
}

fn subst(pat: &Pat, binds: &[Option<Term>]) -> Term {
    match pat {
        // An LHS-bound variable substitutes to its term; an RHS-introduced
        // (binding-form) variable is left as `Term::Var` to be bound during
        // evaluation by the `let`/`chain`/`unify` that introduced it.
        Pat::Var(i) => binds[*i].clone().unwrap_or(Term::Var(*i)),
        Pat::Sym(s) => Term::Sym(Rc::clone(s)),
        Pat::Gnd(a) => Term::Gnd(Rc::new(a.clone())),
        Pat::App(ps) => Term::App(Rc::new(ps.iter().map(|p| subst(p, binds)).collect())),
    }
}

/// Maximum variable-resolution chain length (an infinite-loop guard for a cyclic
/// binding the occurs-check missed).
const MAX_VAR_RESOLVE: usize = 10_000;

/// Replace every bound `Term::Var(i)` with its binding (resolving var->var chains
/// transitively), used by `chain`/`unify`/`let` to substitute the values they
/// bind into their continuation. Unbound vars are left in place (a residual var
/// in a result forces a deopt via `term_has_var`).
fn subst_vars(term: &Term, binds: &HashMap<usize, Term>) -> Term {
    match term {
        Term::Var(i) => {
            // Follow var->var->...->term chains (bounded).
            let mut cur = *i;
            for _ in 0..MAX_VAR_RESOLVE {
                match binds.get(&cur) {
                    Some(Term::Var(j)) => cur = *j,
                    Some(t) => return subst_vars(t, binds),
                    None => return Term::Var(cur),
                }
            }
            Term::Var(cur)
        }
        Term::App(kids) => Term::App(Rc::new(kids.iter().map(|k| subst_vars(k, binds)).collect())),
        _ => term.clone(),
    }
}

/// Outcome of unifying two terms.
enum UnifyResult {
    /// Unified; `map` extended with the most-general unifier.
    Unified,
    /// Definitely not unifiable (a constructor clash).
    NoMatch,
    /// Outside the supported subset (e.g. a cyclic binding) -> deopt.
    Deopt,
}

/// Resolve a term's top-level variable through `map` (var->var->...->term),
/// bounded.
fn resolve_var<'a>(term: &'a Term, map: &'a HashMap<usize, Term>) -> &'a Term {
    let mut t = term;
    for _ in 0..MAX_VAR_RESOLVE {
        match t {
            Term::Var(i) => match map.get(i) {
                Some(next) => t = next,
                None => return t,
            },
            _ => return t,
        }
    }
    t
}

/// Whether variable `i` occurs in `term` (after resolution) -- the occurs check
/// that keeps the unifier from building a cyclic binding.
fn occurs(i: usize, term: &Term, map: &HashMap<usize, Term>) -> bool {
    match resolve_var(term, map) {
        Term::Var(j) => *j == i,
        Term::App(kids) => kids.iter().any(|k| occurs(i, k, map)),
        _ => false,
    }
}

/// Symmetric unification of `a` and `b` (variables on either side), extending the
/// substitution `map`. This is the 4-arg `unify`/`let` primitive: `let` binds the
/// pattern (arg2) variable; `car-atom`/`cdr-atom` bind the pattern (arg1)
/// variables. Deterministic (one MGU or none).
fn unify_terms(a: &Term, b: &Term, map: &mut HashMap<usize, Term>) -> UnifyResult {
    let a = resolve_var(a, map).clone();
    let b = resolve_var(b, map).clone();
    match (&a, &b) {
        (Term::Var(i), Term::Var(j)) if i == j => UnifyResult::Unified,
        (Term::Var(i), other) | (other, Term::Var(i)) => {
            if occurs(*i, other, map) {
                return UnifyResult::Deopt;
            }
            map.insert(*i, other.clone());
            UnifyResult::Unified
        }
        (Term::Sym(x), Term::Sym(y)) => {
            if x == y { UnifyResult::Unified } else { UnifyResult::NoMatch }
        }
        (Term::Gnd(x), Term::Gnd(y)) => {
            if x == y { UnifyResult::Unified } else { UnifyResult::NoMatch }
        }
        (Term::App(xs), Term::App(ys)) => {
            if xs.len() != ys.len() {
                return UnifyResult::NoMatch;
            }
            for (x, y) in xs.iter().zip(ys.iter()) {
                match unify_terms(x, y, map) {
                    UnifyResult::Unified => {}
                    other => return other,
                }
            }
            UnifyResult::Unified
        }
        _ => UnifyResult::NoMatch,
    }
}

/// Iteratively convert an `Atom` to a `Term` (post-order, heap stack -- no
/// recursion, so a very deep input does not overflow). `None` if it contains a
/// variable (outside the supported subset); grounded atoms become `Term::Gnd`.
fn atom_to_term(root: &Atom) -> Option<Term> {
    enum Task<'a> {
        Visit(&'a Atom),
        Build(usize),
    }
    let mut tasks = vec![Task::Visit(root)];
    let mut out: Vec<Term> = Vec::new();
    while let Some(task) = tasks.pop() {
        match task {
            Task::Visit(a) => match a {
                Atom::Symbol(s) => out.push(Term::Sym(Rc::from(s.name()))),
                Atom::Grounded(_) => out.push(Term::Gnd(Rc::new(a.clone()))),
                Atom::Expression(e) => {
                    let kids = e.children();
                    tasks.push(Task::Build(kids.len()));
                    for c in kids.iter().rev() {
                        tasks.push(Task::Visit(c));
                    }
                }
                Atom::Variable(_) => return None,
            },
            Task::Build(n) => {
                let children: Vec<Term> = out.split_off(out.len() - n);
                out.push(Term::App(Rc::new(children)));
            }
        }
    }
    out.pop()
}

/// Whether every RHS-local variable (index `>= lhs_vars`) appearing in `rhs` is
/// introduced as a binder of a *modeled* binding form (`let`/`chain`/`unify`).
/// If any RHS-local var comes from an unmodeled construct (e.g. a `match` pattern
/// in a forward-chaining rule), native cannot bind it, so the rule -- and the
/// program -- must deopt.
fn rhs_local_vars_bound(rhs: &Pat, lhs_vars: usize) -> bool {
    fn binders(p: &Pat, out: &mut HashSet<usize>) {
        match p {
            Pat::Var(i) => {
                out.insert(*i);
            }
            Pat::App(ps) => ps.iter().for_each(|s| binders(s, out)),
            _ => {}
        }
    }
    fn walk(p: &Pat, appearing: &mut HashSet<usize>, introduced: &mut HashSet<usize>) {
        if let Pat::App(ps) = p {
            if let Some(Pat::Sym(h)) = ps.first() {
                match (&**h, ps.len()) {
                    // `let`'s pattern (arg1) and `chain`'s var (arg2) are binders.
                    ("let", 4) => binders(&ps[1], introduced),
                    ("chain", 4) => binders(&ps[2], introduced),
                    // `unify` binds the variables of both unified terms (args 1,2).
                    ("unify", 5) => {
                        binders(&ps[1], introduced);
                        binders(&ps[2], introduced);
                    }
                    _ => {}
                }
            }
            ps.iter().for_each(|s| walk(s, appearing, introduced));
        } else if let Pat::Var(i) = p {
            appearing.insert(*i);
        }
    }
    let mut appearing = HashSet::new();
    let mut introduced = HashSet::new();
    walk(rhs, &mut appearing, &mut introduced);
    appearing
        .iter()
        .all(|&i| i < lhs_vars || introduced.contains(&i))
}

fn atom_to_pat(atom: &Atom, vars: &mut HashMap<String, usize>) -> Option<Pat> {
    match atom {
        Atom::Symbol(s) => Some(Pat::Sym(Rc::from(s.name()))),
        Atom::Variable(v) => {
            let next = vars.len();
            Some(Pat::Var(*vars.entry(v.name().to_string()).or_insert(next)))
        }
        // A grounded literal in a rule (e.g. `0`/`1`) is a grounded pattern.
        Atom::Grounded(_) => Some(Pat::Gnd(atom.clone())),
        Atom::Expression(e) => {
            let mut kids = Vec::with_capacity(e.children().len());
            for c in e.children() {
                kids.push(atom_to_pat(c, vars)?);
            }
            Some(Pat::App(kids))
        }
    }
}

/// Iteratively convert a `Term` back to an `Atom` (post-order, heap stack), so a
/// very deep result does not overflow.
fn term_to_atom(root: &Term) -> Atom {
    enum Task<'a> {
        Visit(&'a Term),
        Build(usize),
    }
    let mut tasks = vec![Task::Visit(root)];
    let mut out: Vec<Atom> = Vec::new();
    while let Some(task) = tasks.pop() {
        match task {
            Task::Visit(Term::Sym(s)) => out.push(Atom::sym(&**s)),
            Task::Visit(Term::Gnd(a)) => out.push((**a).clone()),
            // Unreachable in practice: `reduce_inner` deopts on any result that
            // still contains a `Var` (`term_has_var`) before converting. The
            // placeholder would surface as a divergence (never a silent wrong
            // answer) if that guard were ever bypassed.
            Task::Visit(Term::Var(_)) => out.push(Atom::sym("$<unbound>")),
            Task::Visit(Term::App(kids)) => {
                tasks.push(Task::Build(kids.len()));
                for k in kids.iter().rev() {
                    tasks.push(Task::Visit(k));
                }
            }
            Task::Build(n) => {
                let children: Vec<Atom> = out.split_off(out.len() - n);
                out.push(Atom::expr(children));
            }
        }
    }
    out.pop().expect("non-empty term")
}

#[cfg(test)]
mod tests {
    use super::*;
    use hyperon_atom::gnd::number::Number;
    use hyperon_atom::{CustomExecute, Grounded};
    use std::fmt;

    fn no_stdlib() -> HashSet<String> {
        HashSet::new()
    }

    fn int(a: &Atom) -> i64 {
        match Number::from_atom(a) {
            Some(Number::Integer(n)) => n,
            _ => panic!("expected integer"),
        }
    }

    /// Minimal grounded ops (hyperon-atom only) whose `Display` names match the
    /// pure-op allowlist, so they exercise the native grounded-execution path
    /// without depending on the `hyperon` runner's stdlib ops.
    macro_rules! test_num_op {
        ($name:ident, $disp:literal, $f:expr) => {
            #[derive(Clone, PartialEq, Debug)]
            struct $name;
            impl fmt::Display for $name {
                fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                    write!(f, $disp)
                }
            }
            impl Grounded for $name {
                fn type_(&self) -> Atom {
                    Atom::sym("Op")
                }
                fn as_execute(&self) -> Option<&dyn CustomExecute> {
                    Some(self)
                }
            }
            impl CustomExecute for $name {
                fn execute(&self, args: &[Atom]) -> Result<Vec<Atom>, ExecError> {
                    if args.len() != 2 {
                        return Err(ExecError::IncorrectArgument);
                    }
                    let f: fn(i64, i64) -> Atom = $f;
                    Ok(vec![f(int(&args[0]), int(&args[1]))])
                }
            }
        };
    }
    test_num_op!(TAdd, "+", |a, b| Atom::gnd(Number::Integer(a + b)));
    test_num_op!(TSub, "-", |a, b| Atom::gnd(Number::Integer(a - b)));
    test_num_op!(TEq, "==", |a, b| Atom::gnd(
        hyperon_atom::gnd::bool::Bool(a == b)
    ));

    fn s(n: usize) -> Atom {
        let mut a = Atom::sym("Z");
        for _ in 0..n {
            a = Atom::expr([Atom::sym("S"), a]);
        }
        a
    }

    fn count_rules() -> Vec<(Atom, Atom)> {
        vec![
            (Atom::expr([Atom::sym("count"), Atom::sym("Z")]), Atom::sym("Z")),
            (
                Atom::expr([Atom::sym("count"), Atom::expr([Atom::sym("S"), Atom::var("n")])]),
                Atom::expr([Atom::sym("S"), Atom::expr([Atom::sym("count"), Atom::var("n")])]),
            ),
        ]
    }

    fn reduced(out: NativeOutcome) -> Vec<Atom> {
        match out {
            NativeOutcome::Reduced(v) => v,
            NativeOutcome::Deopt => panic!("unexpected deopt"),
        }
    }

    fn deopts(out: NativeOutcome) -> bool {
        matches!(out, NativeOutcome::Deopt)
    }

    /// A grounded integer literal atom.
    fn num(n: i64) -> Atom {
        Atom::gnd(Number::Integer(n))
    }

    #[test]
    fn count_reduces_to_input_numeral() {
        let ev = NativeEvaluator::compile(&count_rules(), no_stdlib()).unwrap();
        let out = reduced(ev.reduce(&Atom::expr([Atom::sym("count"), s(8)])));
        assert_eq!(out, vec![s(8)]);
    }

    #[test]
    fn deep_recursion_reduces_natively() {
        let ev = NativeEvaluator::compile(&count_rules(), no_stdlib()).unwrap();
        let out = reduced(ev.reduce(&Atom::expr([Atom::sym("count"), s(1000)])));
        assert_eq!(out, vec![s(1000)]);
    }

    #[test]
    fn unreducible_head_returns_self() {
        let ev = NativeEvaluator::compile(&count_rules(), no_stdlib()).unwrap();
        let foo = Atom::expr([Atom::sym("foo"), Atom::sym("a")]);
        assert_eq!(reduced(ev.reduce(&foo)), vec![foo]);
    }

    #[test]
    fn nondeterminism_yields_multiset() {
        // Two rules for `choose` -> the result multiset is [A, B] (no longer a
        // deopt: the multiset path answers it natively).
        let rules = vec![
            (Atom::expr([Atom::sym("choose")]), Atom::sym("A")),
            (Atom::expr([Atom::sym("choose")]), Atom::sym("B")),
        ];
        let ev = NativeEvaluator::compile(&rules, no_stdlib()).unwrap();
        let mut out = reduced(ev.reduce(&Atom::expr([Atom::sym("choose")])));
        out.sort_by_key(|a| a.to_string());
        assert_eq!(out, vec![Atom::sym("A"), Atom::sym("B")]);
    }

    #[test]
    fn diamond_preserves_multiplicity() {
        // (f)->(g)|(h); (g)->A; (h)->A  =>  [A, A] (multiplicity kept, not deduped).
        let rules = vec![
            (Atom::expr([Atom::sym("f")]), Atom::expr([Atom::sym("g")])),
            (Atom::expr([Atom::sym("f")]), Atom::expr([Atom::sym("h")])),
            (Atom::expr([Atom::sym("g")]), Atom::sym("A")),
            (Atom::expr([Atom::sym("h")]), Atom::sym("A")),
        ];
        let ev = NativeEvaluator::compile(&rules, no_stdlib()).unwrap();
        let out = reduced(ev.reduce(&Atom::expr([Atom::sym("f")])));
        assert_eq!(out, vec![Atom::sym("A"), Atom::sym("A")]);
    }

    #[test]
    fn cartesian_multiplicity() {
        // (g)->A|B ; (mk)->(P (g) (g))  =>  4 results.
        let rules = vec![
            (Atom::expr([Atom::sym("g")]), Atom::sym("A")),
            (Atom::expr([Atom::sym("g")]), Atom::sym("B")),
            (
                Atom::expr([Atom::sym("mk")]),
                Atom::expr([Atom::sym("P"), Atom::expr([Atom::sym("g")]), Atom::expr([Atom::sym("g")])]),
            ),
        ];
        let ev = NativeEvaluator::compile(&rules, no_stdlib()).unwrap();
        let out = reduced(ev.reduce(&Atom::expr([Atom::sym("mk")])));
        assert_eq!(out.len(), 4);
    }

    #[test]
    fn collapse_deopts() {
        // collapse is a stdlib `=` rule with `collapse-bind` ordering we do not
        // reproduce -> it must deopt, not be modeled (modeling it gave wrong
        // multiplicity/order on real programs like fizzbuzz).
        let rules = vec![
            (Atom::expr([Atom::sym("g")]), Atom::sym("A")),
            (Atom::expr([Atom::sym("g")]), Atom::sym("B")),
        ];
        let ev = NativeEvaluator::compile(&rules, no_stdlib()).unwrap();
        assert!(deopts(ev.reduce(&Atom::expr([Atom::sym("collapse"), Atom::expr([Atom::sym("g")])]))));
    }

    // --- minimal-MeTTa primitive core (Stage A) -----------------------------

    #[test]
    fn structural_list_primitives() {
        let ev = NativeEvaluator::compile(&count_rules(), no_stdlib()).unwrap();
        let abc = || Atom::expr([Atom::sym("a"), Atom::sym("b"), Atom::sym("c")]);
        // car-atom / cdr-atom / decons-atom / cons-atom over a ground expression.
        assert_eq!(
            reduced(ev.reduce(&Atom::expr([Atom::sym("car-atom"), abc()]))),
            vec![Atom::sym("a")]
        );
        assert_eq!(
            reduced(ev.reduce(&Atom::expr([Atom::sym("cdr-atom"), abc()]))),
            vec![Atom::expr([Atom::sym("b"), Atom::sym("c")])]
        );
        assert_eq!(
            reduced(ev.reduce(&Atom::expr([Atom::sym("decons-atom"), abc()]))),
            vec![Atom::expr([Atom::sym("a"), Atom::expr([Atom::sym("b"), Atom::sym("c")])])]
        );
        assert_eq!(
            reduced(ev.reduce(&Atom::expr([
                Atom::sym("cons-atom"),
                Atom::sym("x"),
                Atom::expr([Atom::sym("b"), Atom::sym("c")]),
            ]))),
            vec![Atom::expr([Atom::sym("x"), Atom::sym("b"), Atom::sym("c")])]
        );
        // car-atom of a non-expression deopts (the reference errors).
        assert!(deopts(ev.reduce(&Atom::expr([Atom::sym("car-atom"), Atom::sym("a")]))));
    }

    #[test]
    fn let_binds_and_reduces() {
        // (= (f $x) (let $v (s $x) (p $v $v))) ; (s _) and (p _ _) are constructors.
        // let binds $v to (s $x) and the body becomes (p (s $x) (s $x)).
        let rules = vec![(
            Atom::expr([Atom::sym("f"), Atom::var("x")]),
            Atom::expr([
                Atom::sym("let"),
                Atom::var("v"),
                Atom::expr([Atom::sym("s"), Atom::var("x")]),
                Atom::expr([Atom::sym("p"), Atom::var("v"), Atom::var("v")]),
            ]),
        )];
        let ev = NativeEvaluator::compile(&rules, no_stdlib()).unwrap();
        let out = reduced(ev.reduce(&Atom::expr([Atom::sym("f"), Atom::sym("z")])));
        assert_eq!(
            out,
            vec![Atom::expr([
                Atom::sym("p"),
                Atom::expr([Atom::sym("s"), Atom::sym("z")]),
                Atom::expr([Atom::sym("s"), Atom::sym("z")]),
            ])]
        );
    }

    #[test]
    fn let_with_arithmetic_value() {
        // (= (g $n) (let $v (+ $n 1) (+ $v $v)))  -- `+` is the grounded TAdd op.
        let rules = vec![(
            Atom::expr([Atom::sym("g"), Atom::var("n")]),
            Atom::expr([
                Atom::sym("let"),
                Atom::var("v"),
                Atom::expr([Atom::gnd(TAdd), Atom::var("n"), num(1)]),
                Atom::expr([Atom::gnd(TAdd), Atom::var("v"), Atom::var("v")]),
            ]),
        )];
        let ev = NativeEvaluator::compile(&rules, no_stdlib()).unwrap();
        // g 4 -> let v = (+ 4 1) ; (+ v v) -> (+ 5 5) -> 10.
        assert_eq!(reduced(ev.reduce(&Atom::expr([Atom::sym("g"), num(4)]))), vec![num(10)]);
    }

    #[test]
    fn chain_and_unify_destructure() {
        // (= (firsttwo $e) (chain (decons-atom $e) $ht (unify ($h $t) $ht ($h $h) Empty)))
        // -- exercises chain (eval decons, bind $ht) + unify (destructure, bind $h).
        let rules = vec![(
            Atom::expr([Atom::sym("firsttwo"), Atom::var("e")]),
            Atom::expr([
                Atom::sym("chain"),
                Atom::expr([Atom::sym("decons-atom"), Atom::var("e")]),
                Atom::var("ht"),
                Atom::expr([
                    Atom::sym("unify"),
                    Atom::expr([Atom::sym("h"), Atom::var("hh")]),
                    Atom::var("ht"),
                    Atom::expr([Atom::sym("pair"), Atom::var("hh")]),
                    Atom::sym("Empty"),
                ]),
            ]),
        )];
        let ev = NativeEvaluator::compile(&rules, no_stdlib()).unwrap();
        // (firsttwo (k v)) -> decons -> (k (v)); unify (h $hh) (k (v)) fails (k != h)
        // -> Empty -> deopt (Empty sentinel). Use a matching head instead:
        // (firsttwo (h v)) -> decons (h (v)); unify (h $hh) (h (v)) -> $hh:=(v) ->
        // (pair (v)).
        let out = reduced(ev.reduce(&Atom::expr([
            Atom::sym("firsttwo"),
            Atom::expr([Atom::sym("h"), Atom::sym("v")]),
        ])));
        assert_eq!(out, vec![Atom::expr([Atom::sym("pair"), Atom::expr([Atom::sym("v")])])]);
    }

    #[test]
    fn user_redefining_let_refuses_native() {
        // `let` is reserved (it is special-cased); a user `=` rule over it forces a
        // whole-program deopt so the special-casing never overrides user intent.
        let rules = vec![(
            Atom::expr([Atom::sym("let"), Atom::var("p"), Atom::var("a"), Atom::var("t")]),
            Atom::sym("redefined"),
        )];
        assert!(NativeEvaluator::compile(&rules, no_stdlib()).is_none());
    }

    #[test]
    fn rule_with_unbound_rhs_var_refuses_native() {
        // RHS var `$y` is neither bound by the LHS nor introduced by a modeled
        // binding form (`let`/`chain`/`unify`) -> native cannot bind it, so the
        // whole program deopts (compile returns None) rather than risk an unbound
        // variable leaking into a result.
        let rules = vec![(
            Atom::expr([Atom::sym("f"), Atom::var("x")]),
            Atom::expr([Atom::sym("g"), Atom::var("y")]),
        )];
        assert!(NativeEvaluator::compile(&rules, no_stdlib()).is_none());
    }

    #[test]
    fn unmodeled_control_form_deopts() {
        // `let*`/`case`/`chain`/... are reducible by the reference but not modeled
        // here -> must deopt, never be returned as an inert constructor (which
        // would be a fast wrong answer).
        let ev = NativeEvaluator::compile(&count_rules(), no_stdlib()).unwrap();
        for form in [
            "let", "let*", "case", "chain", "unify", "function", "collapse", "empty",
            "union", "car-atom", "cdr-atom", "map-atom",
        ] {
            let prog = Atom::expr([Atom::sym(form), Atom::sym("a"), Atom::sym("b")]);
            assert!(deopts(ev.reduce(&prog)), "{form} must deopt, not be a constructor");
        }
    }

    #[test]
    fn reserved_form_redefinition_refuses_native() {
        // A user `=` rule over the modeled reserved form (`if`) -> compile returns
        // None (whole-program deopt), so native never overrides the user's `if`.
        let rules = vec![(
            Atom::expr([Atom::sym("if"), Atom::var("c"), Atom::var("t"), Atom::var("e")]),
            Atom::var("t"),
        )];
        assert!(NativeEvaluator::compile(&rules, no_stdlib()).is_none());
    }

    #[test]
    fn grounded_in_query_with_no_match_returns_self() {
        // `(count 3)` (grounded 3) matches no Peano rule; like the reference, the
        // normal form is the term itself (NOT a deopt anymore).
        let ev = NativeEvaluator::compile(&count_rules(), no_stdlib()).unwrap();
        let g = Atom::expr([Atom::sym("count"), num(3)]);
        assert_eq!(reduced(ev.reduce(&g)), vec![g]);
    }

    #[test]
    fn repeated_variable_consistency() {
        let rules = vec![(
            Atom::expr([Atom::sym("pair"), Atom::var("x"), Atom::var("x")]),
            Atom::expr([Atom::sym("same"), Atom::var("x")]),
        )];
        let ev = NativeEvaluator::compile(&rules, no_stdlib()).unwrap();
        let same = ev.reduce(&Atom::expr([Atom::sym("pair"), Atom::sym("A"), Atom::sym("A")]));
        assert_eq!(reduced(same), vec![Atom::expr([Atom::sym("same"), Atom::sym("A")])]);
        let diff = Atom::expr([Atom::sym("pair"), Atom::sym("A"), Atom::sym("B")]);
        assert_eq!(reduced(ev.reduce(&diff)), vec![diff]);
    }

    // --- grounded arithmetic + lazy `if` ---

    #[test]
    fn grounded_arithmetic_executes() {
        // (= (myinc $x) (+ $x 1)) ; !(myinc 5) -> 6
        let rules = vec![(
            Atom::expr([Atom::sym("myinc"), Atom::var("x")]),
            Atom::expr([Atom::gnd(TAdd), Atom::var("x"), num(1)]),
        )];
        let ev = NativeEvaluator::compile(&rules, no_stdlib()).unwrap();
        let out = reduced(ev.reduce(&Atom::expr([Atom::sym("myinc"), num(5)])));
        assert_eq!(out, vec![num(6)]);
    }

    #[test]
    fn lazy_if_arith_countdown() {
        // (= (down $n) (if (== $n 0) done (down (- $n 1)))) ; !(down 1000) -> done
        // Call-by-value would loop on the else-branch; the lazy `if` does not.
        let rules = vec![(
            Atom::expr([Atom::sym("down"), Atom::var("n")]),
            Atom::expr([
                Atom::sym("if"),
                Atom::expr([Atom::gnd(TEq), Atom::var("n"), num(0)]),
                Atom::sym("done"),
                Atom::expr([Atom::sym("down"), Atom::expr([Atom::gnd(TSub), Atom::var("n"), num(1)])]),
            ]),
        )];
        let ev = NativeEvaluator::compile(&rules, no_stdlib()).unwrap();
        let out = reduced(ev.reduce(&Atom::expr([Atom::sym("down"), num(1000)])));
        assert_eq!(out, vec![Atom::sym("done")]);
    }

    #[test]
    fn unmodeled_stdlib_head_deopts() {
        // A reducible stdlib head we do not model -> deopt (not treated as an inert
        // constructor, which would give a wrong answer).
        let mut stdlib = HashSet::new();
        stdlib.insert("frobnicate".to_string());
        let ev = NativeEvaluator::compile(&count_rules(), stdlib).unwrap();
        let g = Atom::expr([Atom::sym("frobnicate"), Atom::sym("a"), Atom::sym("b")]);
        assert!(deopts(ev.reduce(&g)));
    }

    #[test]
    fn non_allowlisted_grounded_head_deopts() {
        // A grounded op not in the pure allowlist (Display "mystery") must deopt,
        // never be left as a normal form.
        #[derive(Clone, PartialEq, Debug)]
        struct Mystery;
        impl fmt::Display for Mystery {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                write!(f, "mystery")
            }
        }
        impl Grounded for Mystery {
            fn type_(&self) -> Atom {
                Atom::sym("Op")
            }
            fn as_execute(&self) -> Option<&dyn CustomExecute> {
                Some(self)
            }
        }
        impl CustomExecute for Mystery {
            fn execute(&self, _args: &[Atom]) -> Result<Vec<Atom>, ExecError> {
                Ok(vec![Atom::sym("nope")])
            }
        }
        let ev = NativeEvaluator::compile(&count_rules(), no_stdlib()).unwrap();
        let prog = Atom::expr([Atom::gnd(Mystery), num(1)]);
        assert!(deopts(ev.reduce(&prog)));
    }
}
