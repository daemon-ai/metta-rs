//! General predicate tabling (SLG `:- table` via interpret-delegation, §14.20).
//!
//! A recursive, read-only user predicate is registered as a grounded operation
//! that MEMOIZES each call's answer multiset but DELEGATES clause-body evaluation
//! to the Hyperon reference interpreter (so `if`/`case`/`superpose`/higher-order
//! args are handled faithfully, not reimplemented). Nested self/mutual calls in a
//! substituted body are rewritten to their grounded ops so they re-hit the memo,
//! turning the reference's exponential re-derivation of shared sub-goals
//! polynomial. Soundness: scoped to read-only predicates (a call's answer multiset
//! is then a function of its args), and the RG-vs-TM-C differential gate is the
//! arbiter -- on any unsupported shape it declines and the bang deopts.
#![cfg(feature = "reducer")]

use std::cell::{Cell, RefCell};
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use hyperon::metta::runner::stdlib::interpret;
use hyperon::metta::runner::PragmaSettings;
use hyperon::metta::{ARROW_SYMBOL, ATOM_TYPE_UNDEFINED};
use hyperon_atom::matcher::{apply_bindings_to_atom_move, match_atoms};
use hyperon_atom::{Atom, CustomExecute, ExecError, Grounded};
use hyperon_space::DynSpace;

/// Recursion-depth guard: a mis-recognized unbounded predicate (or a genuine
/// cycle) bottoms out here and the call declines (deopts) rather than looping.
const MAX_DEPTH: u64 = 6000;

/// One tabled predicate: its clauses + a per-predicate answer memo.
struct TabledPred {
    /// `(params-after-head, body)` for each `(= (P params) body)` clause.
    rules: Vec<(Vec<Atom>, Atom)>,
    /// Variant call key -> canonicalized answer multiset.
    memo: RefCell<HashMap<String, Vec<Atom>>>,
}

/// Shared registry of all tabled predicates in a program (supports mutual
/// recursion: nested calls in any clause body are rewritten to the relevant
/// predicate's grounded op via the shared registry).
pub struct TabledRegistry {
    preds: HashMap<String, TabledPred>,
    space: DynSpace,
    settings: PragmaSettings,
    salt: Cell<u64>,
    depth: Cell<u64>,
}

impl TabledRegistry {
    /// Recognize the program's tabled predicates from its `(= lhs rhs)` equations
    /// and build the registry, or `None` if there are none. A predicate is tabled
    /// iff its call-closure (over defined predicates) contains a cycle (it is, or
    /// reaches, a recursive predicate) and that whole closure is **read-only** (no
    /// `add-atom`/`remove-atom` anywhere) -- so memoizing a call is sound.
    pub fn build(
        equations: &[(Atom, Atom)],
        space: DynSpace,
        settings: PragmaSettings,
    ) -> Option<Rc<Self>> {
        // Group clauses by head predicate.
        let mut rules: HashMap<String, Vec<(Vec<Atom>, Atom)>> = HashMap::new();
        for (lhs, rhs) in equations {
            if let Atom::Expression(e) = lhs {
                let cs = e.children();
                if let Some(Atom::Symbol(h)) = cs.first() {
                    rules
                        .entry(h.name().to_string())
                        .or_default()
                        .push((cs[1..].to_vec(), rhs.clone()));
                }
            }
        }
        let defined: HashSet<String> = rules.keys().cloned().collect();

        // Call graph over defined predicates + a per-predicate mutation flag.
        let mut calls: HashMap<String, HashSet<String>> = HashMap::new();
        let mut mutates: HashMap<String, bool> = HashMap::new();
        for (p, clauses) in &rules {
            let mut callees = HashSet::new();
            let mut muts = false;
            for (_, body) in clauses {
                collect_calls(body, &defined, &mut callees);
                if mutates_space(body) {
                    muts = true;
                }
            }
            calls.insert(p.clone(), callees);
            mutates.insert(p.clone(), muts);
        }

        // A predicate is genuinely recursive iff one of its callees can reach it
        // back (a cycle through the call graph) -- self or mutual recursion.
        let recursive: HashSet<String> = defined
            .iter()
            .filter(|q| {
                calls
                    .get(*q)
                    .is_some_and(|cs| cs.iter().any(|c| reachable(c, &calls).contains(*q)))
            })
            .cloned()
            .collect();

        // Table a predicate iff it is recursive, its whole call closure is
        // read-only, AND some clause body in that closure makes >= 2 recursive
        // calls -- the tree-recursion / overlapping-subproblem signature that
        // tabling actually accelerates. Linear recursion (<= 1 recursive call per
        // body) gets no sharing benefit and would only add per-call interpret
        // overhead and deep re-entrant stack pressure, so it is excluded.
        let tabled: HashSet<String> = defined
            .iter()
            .filter(|p| {
                if !recursive.contains(*p) {
                    return false;
                }
                let closure = reachable(p, &calls);
                let read_only = closure.iter().all(|q| !*mutates.get(q).unwrap_or(&false));
                if !read_only {
                    return false;
                }
                // Branching: some clause body makes >= 2 recursive calls.
                let branching = closure.iter().any(|q| {
                    rules.get(q).is_some_and(|clauses| {
                        clauses
                            .iter()
                            .any(|(_, body)| count_recursive_calls(body, &recursive) >= 2)
                    })
                });
                // Accumulation: some recursive call grows a structural argument
                // (wraps a bare head variable in a non-arithmetic constructor).
                // Such recursion has no overlapping-subproblem sharing and is
                // unsound under non-ground tabling (the clause-decomposition
                // over-generates), so it is excluded -- it deopts to the
                // reference. Proper handling needs moded/subsumptive tabling (a
                // documented deferral). Detected statically here.
                let accumulates = closure.iter().any(|q| {
                    rules.get(q).is_some_and(|clauses| {
                        clauses
                            .iter()
                            .any(|(params, body)| clause_accumulates(params, body, &recursive))
                    })
                });
                branching && !accumulates
            })
            .cloned()
            .collect();
        if tabled.is_empty() {
            return None;
        }

        let preds: HashMap<String, TabledPred> = tabled
            .into_iter()
            .map(|p| {
                let r = rules.remove(&p).unwrap();
                (p, TabledPred { rules: r, memo: RefCell::new(HashMap::new()) })
            })
            .collect();
        Some(Rc::new(Self { preds, space, settings, salt: Cell::new(0), depth: Cell::new(0) }))
    }

    /// Whether `name` is a tabled predicate.
    pub fn contains(&self, name: &str) -> bool {
        self.preds.contains_key(name)
    }

    /// Build the grounded `TabledOp` atom for `(pred ..)` of the given arity.
    pub fn grounded_op(reg: &Rc<Self>, pred: &str, arity: usize) -> Atom {
        Atom::gnd(TabledOp { reg: reg.clone(), pred: pred.to_string(), arity })
    }

    fn next_salt(&self) -> u64 {
        let s = self.salt.get();
        self.salt.set(s.wrapping_add(1));
        s
    }
}

/// Resolve `(pred args)` with memoization, delegating clause bodies to the
/// reference interpreter. `None` declines (caller deopts).
fn resolve(reg: &Rc<TabledRegistry>, pred: &str, args: &[Atom]) -> Option<Vec<Atom>> {
    let p = reg.preds.get(pred)?;
    let key = variant_key(pred, args);
    if let Some(cached) = p.memo.borrow().get(&key) {
        return Some(cached.iter().map(|a| freshen(a, reg.next_salt())).collect());
    }
    let d = reg.depth.get();
    if d > MAX_DEPTH {
        return None;
    }
    reg.depth.set(d + 1);
    let computed = resolve_uncached(reg, pred, p, args);
    reg.depth.set(d);
    let out = computed?;
    let canon: Vec<Atom> = out.iter().map(canonicalize).collect();
    p.memo.borrow_mut().insert(key, canon);
    Some(out)
}

fn resolve_uncached(
    reg: &Rc<TabledRegistry>,
    pred: &str,
    p: &TabledPred,
    args: &[Atom],
) -> Option<Vec<Atom>> {
    let mut call = vec![Atom::sym(pred)];
    call.extend(args.iter().cloned());
    let call = Atom::expr(call);

    let mut out = Vec::new();
    for (params, body) in &p.rules {
        if params.len() != args.len() {
            continue;
        }
        // Standardize the clause apart, then unify its head with the call.
        let salt = reg.next_salt();
        let mut head = vec![Atom::sym(pred)];
        head.extend(params.iter().map(|x| freshen(x, salt)));
        let head = Atom::expr(head);
        let fbody = freshen(body, salt);
        for env in match_atoms(&head, &call) {
            let body_i = apply_bindings_to_atom_move(fbody.clone(), &env);
            // Nested calls to tabled predicates re-hit the memo (grounded op).
            let body_r = rewrite_nested(reg, &body_i);
            let results = interpret(reg.space.clone(), &body_r, reg.settings.clone()).ok()?;
            out.extend(results);
        }
    }
    Some(out)
}

/// Rewrite `atom`, replacing every `(P args..)` whose head is a tabled predicate
/// with its grounded `TabledOp` (so a nested self/mutual call re-enters the memo).
fn rewrite_nested(reg: &Rc<TabledRegistry>, atom: &Atom) -> Atom {
    let Atom::Expression(e) = atom else { return atom.clone() };
    let cs = e.children();
    let new: Vec<Atom> = cs.iter().map(|c| rewrite_nested(reg, c)).collect();
    if let Some(Atom::Symbol(h)) = cs.first() {
        if reg.preds.contains_key(h.name()) {
            let op = TabledRegistry::grounded_op(reg, h.name(), cs.len() - 1);
            let mut out = vec![op];
            out.extend(new[1..].iter().cloned());
            return Atom::expr(out);
        }
    }
    Atom::expr(new)
}

/// The grounded operation for a tabled predicate.
#[derive(Clone)]
pub struct TabledOp {
    reg: Rc<TabledRegistry>,
    pred: String,
    arity: usize,
}

impl std::fmt::Display for TabledOp {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.pred)
    }
}

impl std::fmt::Debug for TabledOp {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "TabledOp({}/{})", self.pred, self.arity)
    }
}

impl PartialEq for TabledOp {
    fn eq(&self, other: &Self) -> bool {
        self.pred == other.pred && self.arity == other.arity
    }
}

impl Grounded for TabledOp {
    fn type_(&self) -> Atom {
        // (-> %Undefined% .. %Undefined% %Undefined%): args are CALL-BY-VALUE
        // (evaluated before execute), unlike `BackwardOp`/`match` which take raw
        // patterns. General tabling needs evaluated args: a clause body such as
        // `(fc $k target (fc-step current))` passes the *forward-chained value*,
        // not the unevaluated `(fc-step ..)` call.
        let mut t = Vec::with_capacity(self.arity + 2);
        t.push(ARROW_SYMBOL);
        for _ in 0..=self.arity {
            t.push(ATOM_TYPE_UNDEFINED);
        }
        Atom::expr(t)
    }

    fn as_execute(&self) -> Option<&dyn CustomExecute> {
        Some(self)
    }
}

impl CustomExecute for TabledOp {
    fn execute(&self, args: &[Atom]) -> Result<Vec<Atom>, ExecError> {
        match resolve(&self.reg, &self.pred, args) {
            Some(results) => {
                metta_rs::counters::record_predicate_tabled();
                Ok(results)
            }
            None => {
                // Decline -> re-emit the symbol call; the interpreter evaluates it
                // via the program's `=` rules (reference semantics).
                let mut call = vec![Atom::sym(self.pred.as_str())];
                call.extend(args.iter().cloned());
                Ok(vec![Atom::expr(call)])
            }
        }
    }
}

// ---- helpers (self-contained) ----

/// Arithmetic / comparison heads, which "shrink" rather than grow their args.
fn is_arith(name: &str) -> bool {
    matches!(
        name,
        "-" | "+" | "*" | "/" | "%" | "<" | ">" | "<=" | ">=" | "min" | "max"
    )
}

/// Whether `a` mentions the variable named `name`.
fn contains_var(a: &Atom, name: &str) -> bool {
    match a {
        Atom::Variable(v) => v.name() == name,
        Atom::Expression(e) => e.children().iter().any(|c| contains_var(c, name)),
        _ => false,
    }
}

/// Whether a recursive-call argument structurally *grows* the corresponding head
/// argument: the head arg is a bare variable, and the call arg wraps it inside a
/// non-arithmetic, symbol-headed constructor (e.g. `$env` -> `(Cons x $env)`).
fn arg_accumulates(call_arg: &Atom, head_param: &Atom) -> bool {
    let Atom::Variable(hv) = head_param else {
        return false;
    };
    let Atom::Expression(e) = call_arg else {
        return false;
    };
    match e.children().first() {
        // Variable-headed wrapper (higher-order update) -- mode unknown, allow.
        Some(Atom::Symbol(h)) if !is_arith(h.name()) => contains_var(call_arg, &hv.name()),
        _ => false,
    }
}

/// Whether some recursive call in `body` grows a (bare-variable) head argument.
fn clause_accumulates(params: &[Atom], body: &Atom, recursive: &HashSet<String>) -> bool {
    if let Atom::Expression(e) = body {
        let cs = e.children();
        if let Some(Atom::Symbol(h)) = cs.first() {
            if recursive.contains(h.name()) {
                for (i, a) in cs[1..].iter().enumerate() {
                    if let Some(p) = params.get(i) {
                        if arg_accumulates(a, p) {
                            return true;
                        }
                    }
                }
            }
        }
        return cs.iter().any(|c| clause_accumulates(params, c, recursive));
    }
    false
}

/// Count subterm-calls in `body` whose head is a recursive predicate (the
/// tree-recursion sharing signal: >= 2 means overlapping subproblems).
fn count_recursive_calls(body: &Atom, recursive: &HashSet<String>) -> usize {
    let mut n = 0;
    if let Atom::Expression(e) = body {
        let cs = e.children();
        if let Some(Atom::Symbol(h)) = cs.first() {
            if recursive.contains(h.name()) {
                n += 1;
            }
        }
        for c in cs {
            n += count_recursive_calls(c, recursive);
        }
    }
    n
}

/// Collect the defined-predicate heads called anywhere in `body`.
fn collect_calls(body: &Atom, defined: &HashSet<String>, out: &mut HashSet<String>) {
    if let Atom::Expression(e) = body {
        let cs = e.children();
        if let Some(Atom::Symbol(h)) = cs.first() {
            if defined.contains(h.name()) {
                out.insert(h.name().to_string());
            }
        }
        for c in cs {
            collect_calls(c, defined, out);
        }
    }
}

/// Whether `body` mentions a space-mutating op anywhere (so memoizing a call that
/// reaches it would be unsound).
fn mutates_space(body: &Atom) -> bool {
    match body {
        Atom::Symbol(s) => matches!(s.name(), "add-atom" | "remove-atom"),
        Atom::Grounded(_) => {
            matches!(body.to_string().as_str(), "add-atom" | "remove-atom")
        }
        Atom::Expression(e) => e.children().iter().any(mutates_space),
        _ => false,
    }
}

/// Predicates reachable from `start` (inclusive) in the call graph.
fn reachable(start: &str, calls: &HashMap<String, HashSet<String>>) -> HashSet<String> {
    let mut seen = HashSet::new();
    let mut stack = vec![start.to_string()];
    while let Some(p) = stack.pop() {
        if seen.insert(p.clone()) {
            if let Some(cs) = calls.get(&p) {
                stack.extend(cs.iter().cloned());
            }
        }
    }
    seen
}

/// Rename every variable in `a` with a `_t{salt}` suffix (standardize apart).
fn freshen(a: &Atom, salt: u64) -> Atom {
    match a {
        Atom::Variable(v) => Atom::var(format!("{}_t{salt}", v.name())),
        Atom::Expression(e) => {
            Atom::expr(e.children().iter().map(|c| freshen(c, salt)).collect::<Vec<_>>())
        }
        other => other.clone(),
    }
}

/// Rename variables to `$0, $1, ..` by first occurrence (canonical/variant form).
fn canonicalize(a: &Atom) -> Atom {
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
    walk(a, &mut HashMap::new())
}

fn variant_key(pred: &str, args: &[Atom]) -> String {
    let mut v = vec![Atom::sym(pred)];
    v.extend(args.iter().cloned());
    canonicalize(&Atom::expr(v)).to_string()
}
