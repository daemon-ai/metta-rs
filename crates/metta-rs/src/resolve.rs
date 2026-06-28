//! Engine BC: backward-chaining resolution for the goal-directed proof-search
//! idiom (clean-room reimplementation of the SLD-resolution algorithm; see
//! `references/Backward-Chaining-Algorithms-SWI-PeTTa.md`).
//!
//! The deopting `chaining/` corpus is dominated by depth-bounded backward proof
//! search: a recursive predicate `(bc $depth goal)` whose rules `(match &self
//! (rule/ax/kbe ..) ..)` select a clause by unification, recurse on premises via
//! `let*`, and assemble a proof term. The Hyperon reference evaluates this by
//! naive recursion that re-derives shared sub-goals exponentially.
//!
//! This module interprets that fragment -- `match &self` / `let*` / a recursive
//! self-call / constructor terms -- faithfully, reusing Hyperon's own
//! [`match_atoms`] unifier and a space-query closure for the `match &self` steps
//! (so variable freshening and multiset semantics mirror `Metta::run`), with
//! termination driven by the Peano depth counter shrinking on each step. Stage 1
//! is the correct interpreter (no memoization); Stage 2 layers answer tabling on
//! top (the `memo` parameter) to make the search polynomial.
//!
//! Soundness: the recognizer ([`crate`]'s harness side) only routes the exact
//! recognized shapes and the differential gate (RG == TM-C) is the arbiter; any
//! divergence makes the route fail rather than return a wrong answer.

#![cfg(feature = "reducer")]

use std::cell::{Cell, RefCell};
use std::collections::HashMap;

use hyperon_atom::matcher::{apply_bindings_to_atom_move, match_atoms, Bindings};
use hyperon_atom::Atom;

use crate::kernel_adapter::Budget;

thread_local! {
    /// Monotonic salt source for standardizing a rule clause apart on each use.
    static SALT: Cell<u64> = const { Cell::new(0) };
    /// SLG-style answer table: canonical (variant) call key -> answer multiset.
    /// Keyed per `backward_resolve` invocation (cleared at entry). Shared
    /// sub-goals -- the diamond reuse that makes the reference exponential --
    /// are computed once, turning the search polynomial.
    static TABLE: RefCell<HashMap<String, Vec<Atom>>> = RefCell::new(HashMap::new());
}

fn next_salt() -> u64 {
    SALT.with(|c| {
        let s = c.get();
        c.set(s.wrapping_add(1));
        s
    })
}

/// Rename every variable in `a` with a `_r{salt}` suffix. Applied to a rule's
/// params and body together (one salt) so within-clause sharing is preserved
/// while the clause is standardized apart from the goal and from its other uses.
fn freshen_rule(a: &Atom, salt: u64) -> Atom {
    match a {
        Atom::Variable(v) => Atom::var(format!("{}_r{salt}", v.name())),
        Atom::Expression(e) => {
            Atom::expr(e.children().iter().map(|c| freshen_rule(c, salt)).collect::<Vec<_>>())
        }
        other => other.clone(),
    }
}

/// One `(= (PRED params..) body)` rule of the recognized backward-chaining
/// predicate, kept structurally for the interpreter.
#[derive(Debug, Clone)]
pub struct BcRule {
    /// The head argument patterns after `PRED` (the first is usually the Peano
    /// depth counter; the rest are the goal pattern).
    pub params: Vec<Atom>,
    /// The rule's RHS, interpreted by [`eval_body`].
    pub body: Atom,
}

/// The recognized backward-chaining program: the predicate name and its rules.
#[derive(Debug, Clone)]
pub struct BcProgram {
    pub pred: String,
    pub rules: Vec<BcRule>,
}

/// Resolve the call `(PRED call_args..)` against `prog`, returning the multiset of
/// answer terms (proof terms) in rule/derivation order -- the same multiset the
/// reference's `!(PRED call_args..)` enumerates. `query` answers a `(match &self
/// PAT ..)` lookup (the live KB). `memo`, when `Some`, tables each call's answer
/// multiset (Stage 2). Returns `None` (caller deopts) on budget exhaustion or an
/// unsupported body form -- never a wrong/partial answer.
pub fn backward_resolve(
    prog: &BcProgram,
    call_args: &[Atom],
    query: &dyn Fn(&Atom) -> Vec<Bindings>,
    eval: &dyn Fn(&Atom) -> Option<Atom>,
    budget: &Budget,
) -> Option<Vec<Atom>> {
    let mut steps: u64 = 0;
    SALT.with(|c| c.set(0));
    TABLE.with(|t| t.borrow_mut().clear());
    let answers = resolve_call(prog, call_args, query, eval, &mut steps, budget)?;
    // Canonicalize each answer's free variables to `$0, $1, ..` in first-occurrence
    // order, matching how the Hyperon reference renders an evaluated query's
    // residual variables (the differential gate compares result strings).
    Some(answers.iter().map(canonicalize_vars).collect())
}

/// Rename an atom's variables to `$0, $1, ..` by first (left-to-right) occurrence.
fn canonicalize_vars(a: &Atom) -> Atom {
    let mut map: HashMap<String, Atom> = HashMap::new();
    fn walk(a: &Atom, map: &mut HashMap<String, Atom>) -> Atom {
        match a {
            Atom::Variable(v) => {
                let n = map.len();
                map.entry(v.name().to_string())
                    .or_insert_with(|| Atom::var(n.to_string()))
                    .clone()
            }
            Atom::Expression(e) => {
                Atom::expr(e.children().iter().map(|c| walk(c, map)).collect::<Vec<_>>())
            }
            other => other.clone(),
        }
    }
    walk(a, &mut map)
}

/// Resolve one call (the args after `PRED`) by pure depth-bounded SLD: try every
/// rule, unify the call against its head, evaluate the body. Termination is
/// structural -- the Peano depth counter shrinks on each recursive call. (Stage 1
/// has no answer tabling; Stage 2 layers memoization on top.)
fn resolve_call(
    prog: &BcProgram,
    call_args: &[Atom],
    query: &dyn Fn(&Atom) -> Vec<Bindings>,
    eval: &dyn Fn(&Atom) -> Option<Atom>,
    steps: &mut u64,
    budget: &Budget,
) -> Option<Vec<Atom>> {
    bump(steps, budget)?;
    // Answer-table lookup keyed by the call's variant (canonical) form. A hit
    // returns the memoized answers, each freshened so reusing a sub-goal in
    // sibling premises never captures variables. Sound because the depth counter
    // strictly decreases on recursion, so a call is never re-entered while it is
    // being computed (no cycles -> no need for suspension/resumption).
    let key = call_key(call_args);
    if let Some(cached) = TABLE.with(|t| t.borrow().get(&key).cloned()) {
        return Some(cached.iter().map(|a| freshen_rule(a, next_salt())).collect());
    }

    let mut out: Vec<Atom> = Vec::new();
    let call = Atom::expr(call_args.to_vec());
    for rule in &prog.rules {
        if rule.params.len() != call_args.len() {
            continue;
        }
        // Standardize the clause apart: freshen the rule's variables on each use
        // so a recursive re-use of the same rule never captures variables carried
        // in the goal from a parent use of that rule.
        let salt = next_salt();
        let params: Vec<Atom> = rule.params.iter().map(|p| freshen_rule(p, salt)).collect();
        let body = freshen_rule(&rule.body, salt);
        // Unify the call args against the rule's head params, building the rule
        // environment. Done as a single tuple unification so cross-argument
        // variable sharing (e.g. a depth `(S $k)` plus a goal pattern) is honored.
        let head = Atom::expr(params);
        for env in match_atoms(&head, &call) {
            let produced = eval_body(prog, &body, &env, query, eval, steps, budget)?;
            out.extend(produced);
        }
    }
    // Store the canonical answer template, then return a freshened copy.
    let canon: Vec<Atom> = out.iter().map(canonicalize_vars).collect();
    TABLE.with(|t| t.borrow_mut().insert(key, canon));
    Some(out)
}

/// Evaluate a rule body / template under environment `env`, returning the multiset
/// of result terms. Handles the recognized fragment: `(match &self PAT BODY)`,
/// `(let* (BINDINGS) BODY)`, a recursive self-call `(PRED args..)`, and otherwise
/// a constructor term (instantiated under `env`).
fn eval_body(
    prog: &BcProgram,
    body: &Atom,
    env: &Bindings,
    query: &dyn Fn(&Atom) -> Vec<Bindings>,
    eval: &dyn Fn(&Atom) -> Option<Atom>,
    steps: &mut u64,
    budget: &Budget,
) -> Option<Vec<Atom>> {
    bump(steps, budget)?;
    if let Atom::Expression(e) = body {
        let cs = e.children();
        // (match &self PAT TEMPLATE-BODY)
        if cs.len() == 4 && sym_is(&cs[0], "match") {
            // Conjunctive pattern `(, p1 p2 ..)`: match the conjuncts left-to-right,
            // threading the binding environment (PeTTa `spaces.pl` match/4), then
            // evaluate the template under every resulting environment.
            if let Atom::Expression(pe) = &cs[2] {
                let pcs = pe.children();
                if pcs.first().is_some_and(|h| sym_is(h, ",")) {
                    let envs = match_conjuncts(&pcs[1..], env, query, steps, budget)?;
                    let mut out = Vec::new();
                    for e in &envs {
                        out.extend(eval_body(prog, &cs[3], e, query, eval, steps, budget)?);
                    }
                    return Some(out);
                }
            }
            let pat = apply_bindings_to_atom_move(cs[2].clone(), env);
            let mut out = Vec::new();
            for b in query(&pat) {
                // Merge new-over-prev (as the native join does) -- the order the
                // Hyperon `Bindings::merge` expects to avoid spurious failure.
                for merged in b.merge(env).into_iter() {
                    let produced = eval_body(prog, &cs[3], &merged, query, eval, steps, budget)?;
                    out.extend(produced);
                }
            }
            return Some(out);
        }
        // (let* ((P1 R1) (P2 R2) ..) BODY)
        if cs.len() == 3 && sym_is(&cs[0], "let*") {
            if let Atom::Expression(binds) = &cs[1] {
                return eval_letstar(prog, binds.children(), &cs[2], env, query, eval, steps, budget);
            }
            return None;
        }
        // A recursive self-call `(PRED args..)`.
        if let Some(Atom::Symbol(h)) = cs.first() {
            if h.name() == prog.pred {
                let args: Vec<Atom> = cs[1..]
                    .iter()
                    .map(|a| apply_bindings_to_atom_move(a.clone(), env))
                    .collect();
                return resolve_call(prog, &args, query, eval, steps, budget);
            }
        }
    }
    // Otherwise: a constructed answer term -- instantiate, evaluating a grounded
    // combinator (e.g. `(* p1 p2)`) via the callback (the recognizer only admits
    // a whitelisted pure-arithmetic/truth grounded head here).
    eval_term(body, env, eval)
}

/// Instantiate `term` under `env`; if its head is a grounded operation, evaluate
/// it via `eval` (matching the reference's grounded reduction). Returns the
/// single-element answer multiset, or `None` (deopt) if a grounded eval fails.
fn eval_term(term: &Atom, env: &Bindings, eval: &dyn Fn(&Atom) -> Option<Atom>) -> Option<Vec<Atom>> {
    let inst = apply_bindings_to_atom_move(term.clone(), env);
    if is_grounded_headed(&inst) {
        return Some(vec![eval(&inst)?]);
    }
    Some(vec![inst])
}

/// Whether `a` is an expression whose head is a grounded atom (a grounded
/// operation application, e.g. `(* 0.8 0.6)`).
fn is_grounded_headed(a: &Atom) -> bool {
    matches!(a, Atom::Expression(e) if matches!(e.children().first(), Some(Atom::Grounded(_))))
}

/// Match a conjunction of `&self` patterns left-to-right, threading bindings, and
/// return every resulting environment (the cartesian product of per-conjunct
/// matches with shared variables unified). The empty conjunction yields the input
/// environment unchanged (PeTTa's `[',']` base case).
fn match_conjuncts(
    pats: &[Atom],
    env: &Bindings,
    query: &dyn Fn(&Atom) -> Vec<Bindings>,
    steps: &mut u64,
    budget: &Budget,
) -> Option<Vec<Bindings>> {
    bump(steps, budget)?;
    let Some((first, rest)) = pats.split_first() else {
        return Some(vec![env.clone()]);
    };
    let pat = apply_bindings_to_atom_move(first.clone(), env);
    let mut out = Vec::new();
    for b in query(&pat) {
        for merged in b.merge(env).into_iter() {
            out.extend(match_conjuncts(rest, &merged, query, steps, budget)?);
        }
    }
    Some(out)
}

/// Evaluate `(let* ((pat rhs) ..) body)`: bind each `pat` to the multiset of
/// values produced by `rhs` (a `match`, a recursive call, or a plain term),
/// sequencing left-to-right with cartesian fan-out (multiset semantics).
fn eval_letstar(
    prog: &BcProgram,
    binds: &[Atom],
    body: &Atom,
    env: &Bindings,
    query: &dyn Fn(&Atom) -> Vec<Bindings>,
    eval: &dyn Fn(&Atom) -> Option<Atom>,
    steps: &mut u64,
    budget: &Budget,
) -> Option<Vec<Atom>> {
    bump(steps, budget)?;
    let Some((first, rest)) = binds.split_first() else {
        // No more bindings: evaluate the body in the accumulated environment.
        return eval_body(prog, body, env, query, eval, steps, budget);
    };
    // Each binding is `(PAT RHS)`.
    let Atom::Expression(be) = first else { return None };
    let bc = be.children();
    if bc.len() != 2 {
        return None;
    }
    let (pat, rhs) = (&bc[0], &bc[1]);
    let values = eval_rhs(prog, rhs, env, query, eval, steps, budget)?;
    let mut out = Vec::new();
    for v in values {
        // Unify the binding pattern (instantiated under env) with the produced
        // value, extending the environment, then continue with the rest.
        let pat_i = apply_bindings_to_atom_move(pat.clone(), env);
        for ub in match_atoms(&pat_i, &v) {
            for merged in ub.merge(env).into_iter() {
                let produced = eval_letstar(prog, rest, body, &merged, query, eval, steps, budget)?;
                out.extend(produced);
            }
        }
    }
    Some(out)
}

/// Evaluate the RHS of one `let*` binding to a multiset of values: a `(match ..)`
/// lookup, a recursive `(PRED args..)` call, or (otherwise) a single instantiated
/// term.
fn eval_rhs(
    prog: &BcProgram,
    rhs: &Atom,
    env: &Bindings,
    query: &dyn Fn(&Atom) -> Vec<Bindings>,
    eval: &dyn Fn(&Atom) -> Option<Atom>,
    steps: &mut u64,
    budget: &Budget,
) -> Option<Vec<Atom>> {
    if let Atom::Expression(e) = rhs {
        let cs = e.children();
        if (cs.len() == 4 && sym_is(&cs[0], "match")) || (cs.len() == 3 && sym_is(&cs[0], "let*")) {
            return eval_body(prog, rhs, env, query, eval, steps, budget);
        }
        if let Some(Atom::Symbol(h)) = cs.first() {
            if h.name() == prog.pred {
                let args: Vec<Atom> = cs[1..]
                    .iter()
                    .map(|a| apply_bindings_to_atom_move(a.clone(), env))
                    .collect();
                return resolve_call(prog, &args, query, eval, steps, budget);
            }
        }
    }
    // A plain term: instantiate, evaluating a grounded combinator via the callback
    // (e.g. `(* $pa $pg)` -> the product), matching MeTTa `let*` value evaluation.
    eval_term(rhs, env, eval)
}

/// Variant (canonical) key for a call's argument tuple: variables renamed to
/// `$0, $1, ..` by first occurrence, so alpha-equivalent calls share a table
/// entry while a ground constant never aliases a free variable.
fn call_key(args: &[Atom]) -> String {
    canonicalize_vars(&Atom::expr(args.to_vec())).to_string()
}

/// Whether `atom` is the operator `name` -- a symbol with that name, or a grounded
/// op whose `Display` is that name (`match`/`&self` are grounded once loaded, so a
/// symbol-only check would miss them). Mirrors the harness recognizer's
/// `op_display`.
fn sym_is(atom: &Atom, name: &str) -> bool {
    match atom {
        Atom::Symbol(s) => s.name() == name,
        Atom::Grounded(_) => atom.to_string() == name,
        _ => false,
    }
}

/// Charge one interpreter step; `None` (deopt) on budget/deadline exhaustion.
fn bump(steps: &mut u64, budget: &Budget) -> Option<()> {
    *steps += 1;
    if *steps > budget.max_steps {
        return None;
    }
    if let Some(deadline) = budget.deadline {
        if *steps % 1024 == 0 && std::time::Instant::now() >= deadline {
            return None;
        }
    }
    Some(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use hyperon_atom::VariableAtom;

    fn s(n: &str) -> Atom {
        Atom::sym(n)
    }
    fn v(n: &str) -> Atom {
        Atom::var(n)
    }
    fn e(cs: Vec<Atom>) -> Atom {
        Atom::expr(cs)
    }

    // KB-backed query closure that freshens stored atoms with a globally unique
    // salt *per query call* (as a Space does), so reusing a fact in sibling
    // sub-goals never captures variables.
    fn kb_query(facts: Vec<Atom>) -> impl Fn(&Atom) -> Vec<Bindings> {
        let salt = std::cell::Cell::new(0u64);
        move |pat: &Atom| {
            let mut out = Vec::new();
            for f in facts.iter() {
                let s = salt.get();
                salt.set(s + 1);
                let fresh = freshen(f, s);
                for b in match_atoms(pat, &fresh) {
                    out.push(b);
                }
            }
            out
        }
    }

    fn freshen(a: &Atom, salt: u64) -> Atom {
        match a {
            Atom::Variable(var) => {
                Atom::Variable(VariableAtom::new(format!("{}_kb{}", var.name(), salt)))
            }
            Atom::Expression(ex) => {
                Atom::expr(ex.children().iter().map(|c| freshen(c, salt)).collect::<Vec<_>>())
            }
            other => other.clone(),
        }
    }

    fn col(t: Atom) -> Atom {
        // (: a b)
        let Atom::Expression(_) = &t else { unreachable!() };
        t
    }

    fn pc_backward_prog() -> BcProgram {
        // base: (= (bc $depth (: $x $a)) (match &self (ax (: $x $a)) (: $x $a)))
        let base = BcRule {
            params: vec![v("depth"), e(vec![s(":"), v("x"), v("a")])],
            body: e(vec![
                s("match"),
                s("&self"),
                e(vec![s("ax"), e(vec![s(":"), v("x"), v("a")])]),
                e(vec![s(":"), v("x"), v("a")]),
            ]),
        };
        // step: (= (bc (S $k) (: ($f $x1 $x2) $b))
        //          (match &self (rule (: $f (-> $a1 $a2 $b)))
        //            (let* (((: $x1 $a1) (bc $k (: $x1 $a1)))
        //                   ((: $x2 $a2) (bc $k (: $x2 $a2))))
        //              (: ($f $x1 $x2) $b))))
        let sub1 = e(vec![s(":"), v("x1"), v("a1")]);
        let sub2 = e(vec![s(":"), v("x2"), v("a2")]);
        let step = BcRule {
            params: vec![
                e(vec![s("S"), v("k")]),
                e(vec![s(":"), e(vec![v("f"), v("x1"), v("x2")]), v("b")]),
            ],
            body: e(vec![
                s("match"),
                s("&self"),
                e(vec![
                    s("rule"),
                    e(vec![s(":"), v("f"), e(vec![s("->"), v("a1"), v("a2"), v("b")])]),
                ]),
                e(vec![
                    s("let*"),
                    e(vec![
                        e(vec![col(sub1.clone()), e(vec![s("bc"), v("k"), sub1.clone()])]),
                        e(vec![col(sub2.clone()), e(vec![s("bc"), v("k"), sub2.clone()])]),
                    ]),
                    e(vec![s(":"), e(vec![v("f"), v("x1"), v("x2")]), v("b")]),
                ]),
            ]),
        };
        BcProgram { pred: "bc".to_string(), rules: vec![base, step] }
    }

    fn ax(name: &str, ty: Atom) -> Atom {
        e(vec![s("ax"), e(vec![s(":"), s(name), ty])])
    }
    fn imp(a: Atom, b: Atom) -> Atom {
        e(vec![s("Imp"), a, b])
    }
    fn neg(a: Atom) -> Atom {
        e(vec![s("Neg"), a])
    }

    fn pc_kb() -> Vec<Atom> {
        vec![
            ax("ax-1", imp(v("p"), imp(v("q"), v("p")))),
            ax(
                "ax-2",
                imp(
                    imp(v("p"), imp(v("q"), v("r"))),
                    imp(imp(v("p"), v("q")), imp(v("p"), v("r"))),
                ),
            ),
            ax("ax-3", imp(imp(neg(v("p")), neg(v("q"))), imp(v("q"), v("p")))),
            // (rule (: ax-mp (-> (Imp $a $b) $a $b)))
            e(vec![
                s("rule"),
                e(vec![
                    s(":"),
                    s("ax-mp"),
                    e(vec![s("->"), imp(v("a"), v("b")), v("a"), v("b")]),
                ]),
            ]),
        ]
    }

    #[test]
    fn pc_backward_depth1_matches_reference_count() {
        let prog = pc_backward_prog();
        let q = kb_query(pc_kb());
        let depth = e(vec![s("S"), s("Z")]);
        let goal = e(vec![s(":"), v("x"), v("a")]);
        let budget = Budget { max_steps: 50_000_000, max_results: usize::MAX, deadline: None };
        let ev = |_: &Atom| -> Option<Atom> { None };
        let results = backward_resolve(&prog, &[depth, goal], &q, &ev, &budget).expect("resolve");
        let mut strs: Vec<String> = results.iter().map(|a| a.to_string()).collect();
        strs.sort();
        eprintln!("RESULTS ({}):", strs.len());
        for sresult in &strs {
            eprintln!("  {sresult}");
        }
        // Reference (RG) enumerates 9: the 3 axioms + 6 valid ax-mp pairings.
        assert_eq!(strs.len(), 9, "expected 9 results, got {}", strs.len());
    }

    #[test]
    fn pc_backward_depth2_ground_type_matches_reference() {
        // The pc-density `id` case: prove `(Imp P P)` at depth 2; RG finds 4.
        let prog = pc_backward_prog();
        let q = kb_query(pc_kb());
        let depth = e(vec![s("S"), e(vec![s("S"), s("Z")])]);
        let goal = e(vec![s(":"), v("x"), imp(s("P"), s("P"))]);
        let budget = Budget { max_steps: 50_000_000, max_results: usize::MAX, deadline: None };
        let ev = |_: &Atom| -> Option<Atom> { None };
        let results = backward_resolve(&prog, &[depth, goal], &q, &ev, &budget).expect("resolve");
        let mut strs: Vec<String> = results.iter().map(|a| a.to_string()).collect();
        strs.sort();
        eprintln!("DEPTH2 RESULTS ({}):", strs.len());
        for r in &strs {
            eprintln!("  {r}");
        }
        assert_eq!(strs.len(), 4, "expected 4 proofs of (Imp P P), got {}", strs.len());
    }
}
