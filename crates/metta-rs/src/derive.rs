//! In-MORK bulk relational derivation (T5).
//!
//! MORK's kernel rewrites every match of a pattern in one set-at-a-time pass, so
//! computing a transitive closure by forward-chaining to a fixpoint is
//! dramatically faster than the reference interpreter's demand-driven
//! re-derivation (measured ~1.6e3-3.4e4x on reachability over a path-redundant
//! DAG). This module exposes that as a reusable, sound capability behind the
//! `reducer` feature; the auto-router ([`crate`] callers in the harness) uses it
//! to answer the canonical `(unique (reach src))` reachability idiom natively.
//!
//! Soundness: closure is **set-semantics** (a node is reachable or not), matching
//! MORK's set-based `PathMap`. Only symbol-named nodes are supported; anything
//! else returns `None` so the caller deopts to the reference.

use std::collections::{BTreeSet, HashMap, HashSet};
use std::time::Instant;

use hyperon_atom::Atom;
use mork_expr::{item_byte, Tag};

use crate::codec;
use crate::grounded::GroundedRegistry;
use crate::kernel_adapter::{exec, expr, new_var, symbol, var_ref, KernelSpace, MAX_TAG_VALUE};
use crate::kernel_adapter::Budget;

/// Internal marker wrapping a round's delta facts as `(<DELTA> <fact>)` for
/// semi-naive evaluation. Chosen not to collide with program symbols; a program
/// that uses it is rejected (deopt) by [`forward_chain`].
const DELTA: &str = "%mork-delta%";

/// The symbol name of `atom`, if it is a symbol whose name fits MORK's tag limit.
fn symbol_name(atom: &Atom) -> Option<&str> {
    match atom {
        Atom::Symbol(s) => {
            let name = s.name();
            if !name.is_empty() && name.len() <= MAX_TAG_VALUE {
                Some(name)
            } else {
                None
            }
        }
        _ => None,
    }
}

/// Reflexive-transitive reachable set from `src` over the binary relation given
/// by `edges`, computed by set-at-a-time forward-chaining in the MORK kernel.
///
/// Returns the reachable nodes (including `src` itself) as symbol atoms, or
/// `None` if `src` or any edge endpoint is not a plain symbol (unsupported --
/// the caller should deopt to the reference). The result is a **distinct** set,
/// so it matches a `(unique ...)`-wrapped reference query.
pub fn closure_reachable(edges: &[(Atom, Atom)], src: &Atom) -> Option<Vec<Atom>> {
    let src_name = symbol_name(src)?;

    let r = symbol("R");
    let mut kernel = KernelSpace::new();
    for (a, b) in edges {
        let an = symbol_name(a)?;
        let bn = symbol_name(b)?;
        kernel.insert_encoded(&expr(&[&r, &symbol(an), &symbol(bn)]));
    }

    // (, (R $x $z) (R $z $y)) -> (R $x $y)   [vars: x=0, z=1, y=2]
    let p1 = expr(&[&r, &new_var(), &new_var()]);
    let p2 = expr(&[&r, &var_ref(1), &new_var()]);
    let tpl = expr(&[&r, &var_ref(0), &var_ref(2)]);
    let rule = exec(&symbol("c"), &[&p1, &p2], &[&tpl]);

    kernel.run_to_fixpoint(
        &[&rule],
        &Budget {
            max_steps: 1_000_000,
            max_results: usize::MAX,
            deadline: None,
        },
    );

    // Extract R(src, *): every closure fact whose first argument is `src`.
    let registry = GroundedRegistry::new();
    let mut reachable: Vec<Atom> = Vec::new();
    let mut seen = std::collections::HashSet::new();
    seen.insert(src_name.to_string()); // reflexive: src reaches itself
    reachable.push(Atom::sym(src_name));
    for path in kernel.paths() {
        let Ok(Atom::Expression(e)) = codec::decode(&path, &registry) else { continue };
        let cs = e.children();
        if cs.len() == 3 {
            if let (Atom::Symbol(h), Atom::Symbol(x), Atom::Symbol(y)) = (&cs[0], &cs[1], &cs[2]) {
                if h.name() == "R" && x.name() == src_name && seen.insert(y.name().to_string()) {
                    reachable.push(Atom::sym(y.name()));
                }
            }
        }
    }
    Some(reachable)
}

/// A range-restricted relational rule: a conjunctive `body` (patterns sharing
/// variables) deriving one `head` (whose variables must all appear in the body).
/// The MeTTa forward-chaining idiom
/// `(= (ruleN) (match &self <body> (if (not_exist <head>) (add-atom &self <head>) Empty)))`
/// is exactly such a rule -- the `not_exist`+`add-atom` is set-at-a-time insertion
/// with dedup, which is precisely MORK `PathMap` semantics, so the multiset/set
/// boundary does not arise for this regime (Sec 14).
pub struct RelRule {
    pub body: Vec<Atom>,
    pub head: Atom,
}

/// Encode `atom` into kernel bytes within a shared de Bruijn variable scope: the
/// first occurrence of a variable (by name) emits `NewVar` and takes the next
/// index; later occurrences emit `VarRef(index)`. When `allow_new` is false (the
/// head), a not-yet-seen variable is an unsafe (non-range-restricted) rule, so
/// return `None` -> the caller deopts. Grounded atoms and oversize
/// symbols/arities are unsupported (`None`).
fn encode_pattern(atom: &Atom, vars: &mut HashMap<String, u8>, allow_new: bool) -> Option<Vec<u8>> {
    match atom {
        Atom::Symbol(s) => {
            let name = s.name();
            if name.is_empty() || name.len() > MAX_TAG_VALUE {
                return None;
            }
            Some(symbol(name))
        }
        Atom::Variable(v) => {
            let name = v.name().to_string();
            if let Some(&idx) = vars.get(&name) {
                Some(var_ref(idx))
            } else if allow_new {
                let idx = vars.len();
                if idx > MAX_TAG_VALUE {
                    return None;
                }
                vars.insert(name, idx as u8);
                Some(new_var())
            } else {
                None // head variable not bound by the body: unsafe rule
            }
        }
        Atom::Expression(e) => {
            let kids = e.children();
            if kids.len() > MAX_TAG_VALUE {
                return None;
            }
            let mut child_bytes: Vec<Vec<u8>> = Vec::with_capacity(kids.len());
            for c in kids {
                child_bytes.push(encode_pattern(c, vars, allow_new)?);
            }
            let refs: Vec<&[u8]> = child_bytes.iter().map(|b| b.as_slice()).collect();
            Some(expr(&refs))
        }
        Atom::Grounded(_) => None,
    }
}

/// Whether `atom` mentions the symbol `name` anywhere (used to reject programs
/// that would collide with the internal delta marker).
fn mentions_symbol(atom: &Atom, name: &str) -> bool {
    match atom {
        Atom::Symbol(s) => s.name() == name,
        Atom::Expression(e) => e.children().iter().any(|c| mentions_symbol(c, name)),
        _ => false,
    }
}

/// Compile one rule into a kernel `(exec)` record. If `wrap_pos` is `Some(i)`, the
/// `i`-th body pattern is wrapped in `(<DELTA> ..)` -- the semi-naive delta
/// variant, which fires only against facts tagged as "new last round". `loc` must
/// be unique per record so distinct execs do not collide.
fn compile_exec(rule: &RelRule, loc: &str, wrap_pos: Option<usize>) -> Option<Vec<u8>> {
    if loc.len() > MAX_TAG_VALUE {
        return None;
    }
    let mut vars = HashMap::new();
    let mut body_bytes: Vec<Vec<u8>> = Vec::with_capacity(rule.body.len());
    for (i, p) in rule.body.iter().enumerate() {
        let pat = if Some(i) == wrap_pos {
            Atom::expr([Atom::sym(DELTA), p.clone()])
        } else {
            p.clone()
        };
        body_bytes.push(encode_pattern(&pat, &mut vars, true)?);
    }
    let head_bytes = encode_pattern(&rule.head, &mut vars, false)?;
    let loc_bytes = symbol(loc);
    let refs: Vec<&[u8]> = body_bytes.iter().map(|b| b.as_slice()).collect();
    Some(exec(&loc_bytes, &refs, &[&head_bytes]))
}

/// `(<DELTA> <fact>)` wrapper bytes for a stored fact path.
fn wrap_delta(fact: &[u8]) -> Vec<u8> {
    let mut w = vec![item_byte(Tag::Arity(2))];
    w.extend(symbol(DELTA));
    w.extend_from_slice(fact);
    w
}

/// Byte prefix identifying a delta-wrapped path.
fn delta_prefix() -> Vec<u8> {
    let mut p = vec![item_byte(Tag::Arity(2))];
    p.extend(symbol(DELTA));
    p
}

/// All stored data-fact paths (excluding delta-wrapped ones; exec records are
/// already consumed by `run`).
fn untagged_facts(kernel: &KernelSpace, delta_pfx: &[u8]) -> HashSet<Vec<u8>> {
    kernel
        .paths()
        .into_iter()
        .filter(|p| !p.starts_with(delta_pfx))
        .collect()
}

/// Forward-chain `rules` over ground `facts` to a fixpoint in the MORK kernel
/// (set-at-a-time: one firing rewrites every match), returning **all** stored
/// facts (the original facts plus everything derived), decoded. This is the
/// general relational-derivation engine (Stage 2a/2b) -- a multi-rule,
/// conjunctive-body, **semi-naive** generalization of [`closure_reachable`].
/// Returns `None` if any fact has variables, any rule is non-range-restricted, or
/// any atom is outside the supported subset (grounded leaf / oversize / uses the
/// internal delta marker), so the caller deopts.
///
/// Semi-naive: round 0 fires the full rules once (the base layer); each later
/// round tags the *previous* round's new facts as `(<DELTA> fact)` and fires
/// delta-variant rules (one body pattern wrapped in `(<DELTA> ..)`), so a join
/// only ever touches a newly-derived fact -- avoiding the naive re-join of the
/// whole relation every round. The result is identical to the naive fixpoint
/// (verified by test); only the redundant work is removed.
///
/// Soundness: set semantics throughout (MORK `PathMap` dedups), which matches the
/// reference exactly for the corpus's forward-chaining-materialization programs
/// (their `not_exist` guard already enforces dedup); a query whose reference
/// result is a genuine multiset must not be routed here (Sec 14).
pub fn forward_chain(facts: &[Atom], rules: &[RelRule], budget: &Budget) -> Option<Vec<Atom>> {
    // Reject any program that uses the internal delta marker (else tagging would
    // collide with real data).
    if facts.iter().any(|a| mentions_symbol(a, DELTA))
        || rules
            .iter()
            .any(|r| mentions_symbol(&r.head, DELTA) || r.body.iter().any(|p| mentions_symbol(p, DELTA)))
    {
        return None;
    }

    let mut kernel = KernelSpace::new();
    let mut base: HashSet<Vec<u8>> = HashSet::new();
    for f in facts {
        let mut vars = HashMap::new();
        let bytes = encode_pattern(f, &mut vars, false)?;
        if !vars.is_empty() {
            return None; // a "fact" with variables is unsupported
        }
        kernel.insert_encoded(&bytes);
        base.insert(bytes);
    }

    // Precompile: the naive exec per rule (round 0), and the delta-variant execs
    // (one per body position) for the incremental rounds.
    let mut naive: Vec<Vec<u8>> = Vec::with_capacity(rules.len());
    let mut deltas: Vec<Vec<u8>> = Vec::new();
    for (ri, rule) in rules.iter().enumerate() {
        naive.push(compile_exec(rule, &format!("n{ri}"), None)?);
        for pi in 0..rule.body.len() {
            deltas.push(compile_exec(rule, &format!("d{ri}_{pi}"), Some(pi))?);
        }
    }
    let delta_pfx = delta_prefix();

    // Round 0: the base layer (full rules fired once over the seed facts).
    for e in &naive {
        kernel.insert_encoded(e);
    }
    kernel.run(budget);
    let mut all = untagged_facts(&kernel, &delta_pfx);
    let mut frontier: Vec<Vec<u8>> = all.difference(&base).cloned().collect();

    // Incremental rounds: only join against the previous round's new facts.
    let mut rounds = 0u64;
    while !frontier.is_empty() && rounds < budget.max_steps {
        for d in &frontier {
            kernel.insert_encoded(&wrap_delta(d));
        }
        for e in &deltas {
            kernel.insert_encoded(e);
        }
        kernel.run(budget);
        for d in &frontier {
            kernel.remove_encoded(&wrap_delta(d));
        }
        let now = untagged_facts(&kernel, &delta_pfx);
        frontier = now.difference(&all).cloned().collect();
        all = now;
        rounds += 1;
    }

    let registry = GroundedRegistry::new();
    let mut out = Vec::new();
    for path in all {
        if let Ok(atom) = codec::decode(&path, &registry) {
            out.push(atom);
        }
    }
    Some(out)
}

// ---------------------------------------------------------------------------
// Valued forward chaining (truth-carrying closure).
//
// `forward_chain` above is set-semantics over symbol-only facts. NAL/PLN need
// the facts to carry a `(stv f c)` truth that is *computed* per derivation (e.g.
// `Truth_Deduction` of the premises' truths). This is structurally a relational
// closure whose head contains a sub-expression that must be evaluated before the
// fact is inserted -- which the kernel cannot do -- so it runs as an indexed,
// semi-naive join in Rust, with the scalar truth math delegated to a `truth_eval`
// callback (the harness backs it with the native evaluator over the `Truth_*`
// rules). Dedup is on the whole ground fact, so a statement reached by several
// paths yields several beliefs (one per truth); the caller selects best-confidence
// at query time. In-loop revision (merging those beliefs) is out of scope.
// ---------------------------------------------------------------------------

/// A truth-carrying derivation rule: join `body` patterns, bind `truth_var` to the
/// value of `truth_expr` (evaluated over the binding), then instantiate `head`.
#[derive(Debug, Clone)]
pub struct ValuedRule {
    /// Body patterns (each an atom with variables; e.g. `(Belief (Inheritance $a $b) $tab)`).
    pub body: Vec<Atom>,
    /// Head template, containing `truth_var` at the computed-truth position.
    pub head: Atom,
    /// The variable in `head` that holds the computed truth.
    pub truth_var: String,
    /// Expression over the body variables whose evaluated value binds `truth_var`
    /// (e.g. `(Truth_Deduction $tab $tbc)`, or a bare `$t` for an identity lift).
    pub truth_expr: Atom,
}

/// Match ground `fact` against `pat`, extending `binds`. Variables bind to
/// subterms; a repeated variable must bind consistently. Returns false on
/// mismatch (leaving `binds` possibly partially extended -- callers clone first).
fn match_pat(pat: &Atom, fact: &Atom, binds: &mut HashMap<String, Atom>) -> bool {
    match pat {
        Atom::Variable(v) => {
            let name = v.name().to_string();
            match binds.get(&name) {
                Some(bound) => bound == fact,
                None => {
                    binds.insert(name, fact.clone());
                    true
                }
            }
        }
        Atom::Symbol(_) | Atom::Grounded(_) => pat == fact,
        Atom::Expression(pe) => {
            if let Atom::Expression(fe) = fact {
                let pc = pe.children();
                let fc = fe.children();
                if pc.len() != fc.len() {
                    return false;
                }
                pc.iter().zip(fc.iter()).all(|(p, f)| match_pat(p, f, binds))
            } else {
                false
            }
        }
    }
}

/// Substitute bound variables into `tmpl` (unbound variables are left as-is).
fn subst_atom(tmpl: &Atom, binds: &HashMap<String, Atom>) -> Atom {
    match tmpl {
        Atom::Variable(v) => {
            let name = v.name().to_string();
            binds.get(&name).cloned().unwrap_or_else(|| tmpl.clone())
        }
        Atom::Expression(e) => {
            Atom::expr(e.children().iter().map(|c| subst_atom(c, binds)).collect::<Vec<_>>())
        }
        _ => tmpl.clone(),
    }
}

/// True if `a` is variable-free.
fn atom_is_ground(a: &Atom) -> bool {
    match a {
        Atom::Variable(_) => false,
        Atom::Expression(e) => e.children().iter().all(atom_is_ground),
        _ => true,
    }
}

/// The leading symbol name of `(head ...)`, for head-indexed candidate pruning.
fn head_sym(a: &Atom) -> Option<&str> {
    if let Atom::Expression(e) = a {
        if let Some(Atom::Symbol(s)) = e.children().first() {
            return Some(s.name());
        }
    }
    None
}

/// Recursively join `body[i..]` against the indexed fact sets, where position
/// `delta_pos` is matched only against `frontier` (semi-naive) and the rest
/// against `all`. Completed bindings are pushed to `out`.
#[allow(clippy::too_many_arguments)]
fn join_body(
    body: &[Atom],
    i: usize,
    delta_pos: usize,
    frontier_by_head: &HashMap<Option<String>, Vec<Atom>>,
    all_by_head: &HashMap<Option<String>, Vec<Atom>>,
    binds: HashMap<String, Atom>,
    out: &mut Vec<HashMap<String, Atom>>,
) {
    if i == body.len() {
        out.push(binds);
        return;
    }
    let pat = &body[i];
    let key = head_sym(pat).map(|s| s.to_string());
    let index = if i == delta_pos { frontier_by_head } else { all_by_head };
    if let Some(cands) = index.get(&key) {
        for fact in cands {
            let mut b = binds.clone();
            if match_pat(pat, fact, &mut b) {
                join_body(body, i + 1, delta_pos, frontier_by_head, all_by_head, b, out);
            }
        }
    }
}

/// Group facts by their head symbol (for candidate pruning during the join).
fn index_by_head(facts: &[Atom]) -> HashMap<Option<String>, Vec<Atom>> {
    let mut idx: HashMap<Option<String>, Vec<Atom>> = HashMap::new();
    for f in facts {
        idx.entry(head_sym(f).map(|s| s.to_string())).or_default().push(f.clone());
    }
    idx
}

/// Truth-carrying forward chaining to a fixpoint. Returns all facts (base +
/// derived) as ground atoms, or `None` (deopt) if a derived head is not ground,
/// `truth_eval` declines, or the budget is exceeded.
///
/// `truth_eval` reduces a ground truth expression (e.g. `(Truth_Deduction (stv ..)
/// (stv ..))`) to its value; returning `None` aborts the whole derivation.
pub fn forward_chain_valued(
    facts: &[Atom],
    rules: &[ValuedRule],
    truth_eval: &dyn Fn(&Atom) -> Option<Atom>,
    budget: &Budget,
) -> Option<Vec<Atom>> {
    // `Atom` is not `Hash`; dedup on a canonical string key (ground facts only,
    // so Display is a stable, injective-enough identity here).
    let mut all: HashSet<String> = HashSet::new();
    let mut all_vec: Vec<Atom> = Vec::new();
    for f in facts {
        if all.insert(f.to_string()) {
            all_vec.push(f.clone());
        }
    }
    let mut frontier: Vec<Atom> = all_vec.clone();
    let mut steps: u64 = 0;

    while !frontier.is_empty() {
        if steps > budget.max_steps {
            return None;
        }
        if let Some(deadline) = budget.deadline {
            if Instant::now() >= deadline {
                return None;
            }
        }
        let all_by_head = index_by_head(&all_vec);
        let frontier_by_head = index_by_head(&frontier);

        let mut produced: Vec<Atom> = Vec::new();
        for rule in rules {
            for delta_pos in 0..rule.body.len() {
                let mut bindings: Vec<HashMap<String, Atom>> = Vec::new();
                join_body(
                    &rule.body,
                    0,
                    delta_pos,
                    &frontier_by_head,
                    &all_by_head,
                    HashMap::new(),
                    &mut bindings,
                );
                for mut b in bindings {
                    steps += 1;
                    if steps > budget.max_steps {
                        return None;
                    }
                    // Evaluate the truth expression over the binding.
                    let expr = subst_atom(&rule.truth_expr, &b);
                    if !atom_is_ground(&expr) {
                        return None;
                    }
                    let tv = truth_eval(&expr)?;
                    b.insert(rule.truth_var.clone(), tv);
                    let head = subst_atom(&rule.head, &b);
                    if !atom_is_ground(&head) {
                        return None;
                    }
                    produced.push(head);
                }
            }
        }

        let mut added: Vec<Atom> = Vec::new();
        for h in produced {
            if all.insert(h.to_string()) {
                added.push(h.clone());
                all_vec.push(h);
            }
        }
        frontier = added;
    }

    Some(all_vec)
}

/// Incrementally maintain a forward-chaining closure: given the `prior` closure
/// (a previous `forward_chain` result) and the `added` base facts asserted since,
/// derive only the new consequences instead of recomputing from scratch. Seeds the
/// semi-naive frontier with `added` (skipping the round-0 full fire, which `prior`
/// already reflects), so the work is proportional to the delta's consequences, not
/// the whole closure. Returns the new closure (a superset of `prior`), or `None`
/// (deopt to a full recompute) on the same unsupported shapes as [`forward_chain`].
///
/// Sound for monotonic rule sets: the least fixpoint over `base + added` equals the
/// fixpoint over `base` (= `prior`) extended by `added`'s consequences -- which is
/// exactly the semi-naive delta seeded with `added`. Caller guarantees `added` is
/// purely additive (removals must recompute).
pub fn forward_chain_incremental(
    prior: &[Atom],
    added: &[Atom],
    rules: &[RelRule],
    budget: &Budget,
) -> Option<Vec<Atom>> {
    if prior.iter().chain(added).any(|a| mentions_symbol(a, DELTA))
        || rules
            .iter()
            .any(|r| mentions_symbol(&r.head, DELTA) || r.body.iter().any(|p| mentions_symbol(p, DELTA)))
    {
        return None;
    }
    if added.is_empty() {
        return Some(prior.to_vec());
    }

    let mut kernel = KernelSpace::new();
    let mut all: HashSet<Vec<u8>> = HashSet::new();
    // Seed the kernel with the prior closure (already-derived facts).
    for f in prior {
        let mut vars = HashMap::new();
        let bytes = encode_pattern(f, &mut vars, false)?;
        if !vars.is_empty() {
            return None;
        }
        kernel.insert_encoded(&bytes);
        all.insert(bytes);
    }
    // The frontier is exactly the newly-added facts (those not already present).
    let mut frontier: Vec<Vec<u8>> = Vec::new();
    for f in added {
        let mut vars = HashMap::new();
        let bytes = encode_pattern(f, &mut vars, false)?;
        if !vars.is_empty() {
            return None;
        }
        kernel.insert_encoded(&bytes);
        if all.insert(bytes.clone()) {
            frontier.push(bytes);
        }
    }

    // Delta-variant execs only -- no round-0 naive fire (the prior closure already
    // reflects firing the full rules over the prior base).
    let mut deltas: Vec<Vec<u8>> = Vec::new();
    for (ri, rule) in rules.iter().enumerate() {
        for pi in 0..rule.body.len() {
            deltas.push(compile_exec(rule, &format!("d{ri}_{pi}"), Some(pi))?);
        }
    }
    let delta_pfx = delta_prefix();

    let mut rounds = 0u64;
    while !frontier.is_empty() && rounds < budget.max_steps {
        for d in &frontier {
            kernel.insert_encoded(&wrap_delta(d));
        }
        for e in &deltas {
            kernel.insert_encoded(e);
        }
        kernel.run(budget);
        for d in &frontier {
            kernel.remove_encoded(&wrap_delta(d));
        }
        let now = untagged_facts(&kernel, &delta_pfx);
        frontier = now.difference(&all).cloned().collect();
        all = now;
        rounds += 1;
    }

    let registry = GroundedRegistry::new();
    let mut out = Vec::new();
    for path in all {
        if let Ok(atom) = codec::decode(&path, &registry) {
            out.push(atom);
        }
    }
    Some(out)
}

// ---------------------------------------------------------------------------
// Revised (in-loop truth revision) forward chaining.
//
// `forward_chain_valued` keeps one belief per *derivation* (a statement reached
// by k paths yields k beliefs) and the caller picks best-confidence. Faithful
// NAL/PLN instead *revises*: a statement's belief pools the evidence of its
// distinct derivations into one higher-confidence truth, and that revised truth
// feeds *further* inference (in-loop propagation). This is a least fixpoint over
// the truth lattice: deduction confidence is monotone in its inputs and revision
// is monotone-increasing & bounded, so chaotic iteration converges (Knaster-
// Tarski). We evaluate it by recompute-all rounds (each round is a pure function
// of the prior round's beliefs), which is deterministic and order-independent.
//
// The recognized idiom is transitive deduction with revision over a binary
// relation: belief(a,c) = REVISE over { lift: edge(a,c,t) -> t } and
// { deduce: edge(b,c,tbc), belief(a,b) -> DEDUCT(belief(a,b), tbc) }.
//
// Generalized to N derivations with **evidential stamps** (NARS): each belief
// carries the set of base edges it used, and a statement's derivations are pooled
// by a deterministic *ascending-confidence greedy disjoint-stamp* fold -- a
// derivation is revised in only if its stamp is disjoint from the accumulator's,
// so overlapping/correlated evidence (shared sub-paths, cycles) is not double-
// counted. The fixpoint then converges even on cyclic graphs (a self-overlapping
// re-derivation is not re-pooled). The ascending-confidence sort makes the fold
// order canonical, so a reference oracle folding the same derivations in the same
// order matches byte-for-byte (the disjoint case); the shared/cyclic cases have no
// such oracle and are validated by hand-computed unit tests.

/// The confidence (`c` of `(stv f c)`) used as the canonical fold-order key.
fn stv_conf(tv: &Atom) -> Option<f64> {
    if let Atom::Expression(e) = tv {
        let cs = e.children();
        if cs.len() == 3 {
            return cs[2].to_string().parse::<f64>().ok();
        }
    }
    None
}

/// In-loop truth-revision fixpoint with evidential stamps. `edges` are ground
/// `(a, c, tv)` triples; `deduct_fn`/`revise_fn` name the binary truth functions;
/// `eval` reduces a ground `(fn x y)` truth expression (declining -> deopt).
/// Returns one revised belief per derivable statement as `(a, c, tv)`, or `None`
/// (deopt) if any node is not a symbol, a truth value is not `(stv f c)`, `eval`
/// declines, or the budget is exceeded.
pub fn forward_chain_revised(
    edges: &[(Atom, Atom, Atom)],
    deduct_fn: &str,
    revise_fn: &str,
    eval: &dyn Fn(&Atom) -> Option<Atom>,
    budget: &Budget,
) -> Option<Vec<(Atom, Atom, Atom)>> {
    // The lift truth + its evidence id, keyed by (src,dst); and edges keyed by
    // source for the deduce join belief(a,b)+edge(b,c). Evidence id = the base
    // edge's canonical "a|c".
    let mut lift: HashMap<(String, String), (Atom, String)> = HashMap::new();
    let mut by_src: HashMap<String, Vec<(String, Atom, String)>> = HashMap::new();
    let mut node_atom: HashMap<String, Atom> = HashMap::new();
    for (a, c, tv) in edges {
        let an = symbol_name(a)?.to_string();
        let cn = symbol_name(c)?.to_string();
        let id = format!("{an}|{cn}");
        node_atom.entry(an.clone()).or_insert_with(|| a.clone());
        node_atom.entry(cn.clone()).or_insert_with(|| c.clone());
        lift.insert((an.clone(), cn.clone()), (tv.clone(), id.clone()));
        by_src.entry(an).or_default().push((cn, tv.clone(), id));
    }

    // belief[(a,c)] = (revised truth, evidential stamp). Recompute-all rounds.
    type Belief = (Atom, BTreeSet<String>);
    let mut belief: HashMap<(String, String), Belief> = HashMap::new();
    let mut steps: u64 = 0;
    loop {
        if let Some(deadline) = budget.deadline {
            if Instant::now() >= deadline {
                return None;
            }
        }
        // This round's derivations per statement: lift + deduce, each with a stamp.
        let mut contrib: HashMap<(String, String), Vec<Belief>> = HashMap::new();
        for ((a, c), (tv, id)) in &lift {
            let mut s = BTreeSet::new();
            s.insert(id.clone());
            contrib.entry((a.clone(), c.clone())).or_default().push((tv.clone(), s));
        }
        for ((a, b), (tab, sab)) in &belief {
            if let Some(outs) = by_src.get(b) {
                for (c, tbc, idbc) in outs {
                    steps += 1;
                    if steps > budget.max_steps {
                        return None;
                    }
                    let expr = Atom::expr([Atom::sym(deduct_fn), tab.clone(), tbc.clone()]);
                    let tv = eval(&expr)?;
                    let mut s = sab.clone();
                    s.insert(idbc.clone());
                    contrib.entry((a.clone(), c.clone())).or_default().push((tv, s));
                }
            }
        }
        // Fold each statement's derivations in two deterministic phases:
        //   (1) SELECT a maximal disjoint-stamp set, taking derivations in
        //       *descending* confidence so the highest-confidence representative
        //       wins on overlap (stable -- a lower-confidence cyclic re-derivation
        //       that overlaps is rejected, so the fixpoint converges);
        //   (2) FOLD the selected set in *ascending* confidence (the canonical
        //       order the reference oracle's `isort`+`foldl` uses), so on a disjoint
        //       graph (all selected) the result matches RG byte-for-byte.
        let mut next: HashMap<(String, String), Belief> = HashMap::new();
        for (key, derivs) in contrib {
            let mut keyed: Vec<(f64, String, Atom, BTreeSet<String>)> =
                Vec::with_capacity(derivs.len());
            for (tv, s) in derivs {
                let conf = stv_conf(&tv)?; // non-`stv` truth -> deopt
                let ss = s.iter().cloned().collect::<Vec<_>>().join(",");
                keyed.push((conf, ss, tv, s));
            }
            // (1) selection: descending confidence (tiebreak stamp string).
            keyed.sort_by(|x, y| {
                y.0.partial_cmp(&x.0).unwrap_or(std::cmp::Ordering::Equal).then_with(|| x.1.cmp(&y.1))
            });
            let mut selected: Vec<(f64, String, Atom)> = Vec::new();
            let mut used: BTreeSet<String> = BTreeSet::new();
            for (conf, ss, tv, s) in keyed {
                if used.is_disjoint(&s) {
                    used.extend(s);
                    selected.push((conf, ss, tv));
                }
            }
            // (2) fold: ascending confidence (tiebreak stamp string).
            selected.sort_by(|x, y| {
                x.0.partial_cmp(&y.0).unwrap_or(std::cmp::Ordering::Equal).then_with(|| x.1.cmp(&y.1))
            });
            let mut it = selected.into_iter();
            let (_, _, mut acc_tv) = it.next().unwrap();
            for (_, _, tv) in it {
                let expr = Atom::expr([Atom::sym(revise_fn), acc_tv.clone(), tv]);
                acc_tv = eval(&expr)?;
            }
            next.insert(key, (acc_tv, used));
        }
        // Converged iff the belief map is unchanged (truth string + stamp).
        let same = next.len() == belief.len()
            && next.iter().all(|(k, (tv, s))| {
                belief.get(k).map(|(ptv, ps)| ptv.to_string() == tv.to_string() && ps == s).unwrap_or(false)
            });
        if same {
            break;
        }
        belief = next;
        steps += 1;
        if steps > budget.max_steps {
            return None;
        }
    }

    let mut out = Vec::with_capacity(belief.len());
    for ((a, c), (tv, _stamp)) in belief {
        out.push((node_atom[&a].clone(), node_atom[&c].clone(), tv));
    }
    Some(out)
}

// ---------------------------------------------------------------------------
// General tabling (memoized backward chaining for recursive relational queries).
//
// `closure_reachable` answers exactly one shape (binary reflexive-transitive
// reachability). This generalizes it to any *linear-recursive relational
// predicate*: a predicate whose rules either yield a ground answer template or
// `match` KB facts (possibly a conjunction) and *tail-call* a tabled predicate.
// It covers n-ary predicates, conjunctive bodies, multiple relations, and mutual
// recursion. The evaluation is **linear tabling**: a fixpoint over a
// `call -> answer-set` table where only ground calls reachable from the query are
// tabled (demand-driven), so the reference's exponential per-path recomputation
// becomes polynomial. As with `closure_reachable`, the result is the *distinct*
// answer set, so a routed query must be `unique`-wrapped to match the reference.
// ---------------------------------------------------------------------------

/// The body of a recognized tabled rule (see [`tabled_query`]).
#[derive(Debug, Clone)]
pub enum TabBody {
    /// A ground-when-bound answer template over the rule's variables.
    Answer(Atom),
    /// Match a conjunction of KB patterns (binding variables), then continue.
    Match { pats: Vec<Atom>, cont: Box<TabBody> },
    /// A tail call to a tabled predicate; its answers are this branch's answers.
    TailCall { pred: String, args: Vec<Atom> },
}

/// One recognized rule of a tabled predicate: `(= (pred params..) body)`.
#[derive(Debug, Clone)]
pub struct TabRule {
    pub pred: String,
    pub params: Vec<Atom>,
    pub body: TabBody,
}

/// Canonical key for a ground call `(pred arg..)`.
fn call_key(pred: &str, args: &[Atom]) -> String {
    let mut k = String::from(pred);
    for a in args {
        k.push('\u{1}');
        k.push_str(&a.to_string());
    }
    k
}

/// Collect every consistent binding extension of `binds` that matches the
/// conjunction `pats[i..]` against `facts_by_head`, pushing each completed
/// binding to `out`.
fn collect_conj_binds(
    pats: &[Atom],
    i: usize,
    binds: &HashMap<String, Atom>,
    facts_by_head: &HashMap<Option<String>, Vec<Atom>>,
    out: &mut Vec<HashMap<String, Atom>>,
) {
    if i == pats.len() {
        out.push(binds.clone());
        return;
    }
    let key = head_sym(&pats[i]).map(|s| s.to_string());
    if let Some(cands) = facts_by_head.get(&key) {
        for f in cands {
            let mut b = binds.clone();
            if match_pat(&pats[i], f, &mut b) {
                collect_conj_binds(pats, i + 1, &b, facts_by_head, out);
            }
        }
    }
}

/// Evaluate a tabled rule `body` under `binds`, returning the branch's answers,
/// or `None` (deopt) on a non-ground answer/tail-call argument. Tail calls read
/// the callee's *current* tabled answers and record the call in `seen` so the
/// fixpoint registers and resumes it.
#[allow(clippy::too_many_arguments)]
fn eval_tab_body(
    body: &TabBody,
    binds: &HashMap<String, Atom>,
    answers: &HashMap<String, Vec<Atom>>,
    facts_by_head: &HashMap<Option<String>, Vec<Atom>>,
    seen: &mut Vec<(String, Vec<Atom>)>,
    steps: &mut u64,
    budget: &Budget,
) -> Option<Vec<Atom>> {
    *steps += 1;
    if *steps > budget.max_steps {
        return None;
    }
    match body {
        TabBody::Answer(tmpl) => {
            let a = subst_atom(tmpl, binds);
            if atom_is_ground(&a) {
                Some(vec![a])
            } else {
                None // a free variable would survive into the answer set
            }
        }
        TabBody::TailCall { pred, args } => {
            let gargs: Vec<Atom> = args.iter().map(|a| subst_atom(a, binds)).collect();
            if !gargs.iter().all(atom_is_ground) {
                return None;
            }
            let key = call_key(pred, &gargs);
            let out = answers.get(&key).cloned().unwrap_or_default();
            seen.push((pred.clone(), gargs));
            Some(out)
        }
        TabBody::Match { pats, cont } => {
            let mut binds_out: Vec<HashMap<String, Atom>> = Vec::new();
            collect_conj_binds(pats, 0, binds, facts_by_head, &mut binds_out);
            let mut acc: Vec<Atom> = Vec::new();
            for b in binds_out {
                let part = eval_tab_body(cont, &b, answers, facts_by_head, seen, steps, budget)?;
                acc.extend(part);
            }
            Some(acc)
        }
    }
}

/// Answer the recursive query `(query_pred query_args..)` by linear tabling over
/// `rules` and the ground KB `facts`, returning the **distinct** answer set (the
/// `unique`-wrapped reference semantics). `query_args` must be ground. Returns
/// `None` (deopt) if any rule body is outside the recognized class, a call would
/// be non-ground, or the budget is exceeded. Terminates: ground calls and answers
/// are finite over a finite KB.
pub fn tabled_query(
    rules: &[TabRule],
    query_pred: &str,
    query_args: &[Atom],
    facts: &[Atom],
    budget: &Budget,
) -> Option<Vec<Atom>> {
    if !query_args.iter().all(atom_is_ground) {
        return None;
    }
    let facts_by_head = index_by_head(facts);

    // The call table: discovery-ordered calls + per-call answer set (dedup by
    // canonical string).
    let mut calls: Vec<(String, Vec<Atom>)> = Vec::new();
    let mut registered: HashSet<String> = HashSet::new();
    let mut answers: HashMap<String, Vec<Atom>> = HashMap::new();
    let mut answer_seen: HashMap<String, HashSet<String>> = HashMap::new();

    let mut register = |pred: &str,
                        args: Vec<Atom>,
                        calls: &mut Vec<(String, Vec<Atom>)>,
                        registered: &mut HashSet<String>,
                        answers: &mut HashMap<String, Vec<Atom>>,
                        answer_seen: &mut HashMap<String, HashSet<String>>|
     -> bool {
        let key = call_key(pred, &args);
        if registered.insert(key.clone()) {
            calls.push((pred.to_string(), args));
            answers.insert(key.clone(), Vec::new());
            answer_seen.insert(key, HashSet::new());
            true
        } else {
            false
        }
    };

    register(
        query_pred,
        query_args.to_vec(),
        &mut calls,
        &mut registered,
        &mut answers,
        &mut answer_seen,
    );

    let mut steps: u64 = 0;
    loop {
        if let Some(deadline) = budget.deadline {
            if Instant::now() >= deadline {
                return None;
            }
        }
        let mut changed = false;
        let mut newly_seen: Vec<(String, Vec<Atom>)> = Vec::new();
        // Snapshot the current call set; new calls discovered this pass are
        // registered after it and evaluated next pass (resumption).
        let snapshot: Vec<(String, Vec<Atom>)> = calls.clone();
        let mut staged: Vec<(String, Atom)> = Vec::new(); // (call key, one answer)
        for (pred, args) in &snapshot {
            for rule in rules.iter().filter(|r| &r.pred == pred) {
                if rule.params.len() != args.len() {
                    continue;
                }
                let mut binds: HashMap<String, Atom> = HashMap::new();
                let mut ok = true;
                for (p, a) in rule.params.iter().zip(args.iter()) {
                    if !match_pat(p, a, &mut binds) {
                        ok = false;
                        break;
                    }
                }
                if !ok {
                    continue;
                }
                let produced = eval_tab_body(
                    &rule.body,
                    &binds,
                    &answers,
                    &facts_by_head,
                    &mut newly_seen,
                    &mut steps,
                    budget,
                )?;
                let key = call_key(pred, args);
                for a in produced {
                    staged.push((key.clone(), a));
                }
            }
        }
        // Apply staged answers.
        for (key, a) in staged {
            let seen = answer_seen.get_mut(&key).unwrap();
            if seen.insert(a.to_string()) {
                answers.get_mut(&key).unwrap().push(a);
                changed = true;
            }
        }
        // Register calls discovered this pass.
        for (pred, args) in newly_seen {
            if register(
                &pred,
                args,
                &mut calls,
                &mut registered,
                &mut answers,
                &mut answer_seen,
            ) {
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    Some(answers.remove(&call_key(query_pred, query_args)).unwrap_or_default())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sym(s: &str) -> Atom {
        Atom::sym(s)
    }

    fn edge(a: &str, b: &str) -> (Atom, Atom) {
        (sym(a), sym(b))
    }

    fn reachable_names(edges: &[(Atom, Atom)], src: &str) -> Vec<String> {
        let mut names: Vec<String> = closure_reachable(edges, &sym(src))
            .expect("symbol nodes are supported")
            .into_iter()
            .map(|a| a.to_string())
            .collect();
        names.sort();
        names
    }

    #[test]
    fn chain_reaches_all_successors_reflexively() {
        // k0 -> k1 -> k2 -> k3
        let edges = [edge("k0", "k1"), edge("k1", "k2"), edge("k2", "k3")];
        assert_eq!(reachable_names(&edges, "k0"), vec!["k0", "k1", "k2", "k3"]);
        assert_eq!(reachable_names(&edges, "k2"), vec!["k2", "k3"]);
    }

    #[test]
    fn fibonacci_dag_reaches_all_nodes_once() {
        // i -> i+1 and i -> i+2: many paths, but the reachable SET is {k0..k5}.
        let n = 5usize;
        let mut edges = Vec::new();
        for i in 0..n {
            edges.push(edge(&format!("k{i}"), &format!("k{}", i + 1)));
            if i + 2 <= n {
                edges.push(edge(&format!("k{i}"), &format!("k{}", i + 2)));
            }
        }
        let expected: Vec<String> = (0..=n).map(|i| format!("k{i}")).collect();
        let mut sorted_expected = expected.clone();
        sorted_expected.sort();
        assert_eq!(reachable_names(&edges, "k0"), sorted_expected);
    }

    #[test]
    fn non_symbol_node_is_unsupported() {
        let edges = [(Atom::sym("a"), Atom::value(7i64))];
        assert!(closure_reachable(&edges, &Atom::sym("a")).is_none());
    }

    // --- general forward-chaining engine (Stage 2a) -------------------------

    fn v(n: &str) -> Atom {
        Atom::var(n)
    }
    fn e(items: Vec<Atom>) -> Atom {
        Atom::expr(items)
    }

    #[test]
    fn forward_chain_matches_clr2_predecessor_query() {
        // The real `transitive_closure_clr2` program (sparql2metta): forward-chain
        // ancestor (`Predecessor`) + female-ancestor (`FemPredecessor`) relations,
        // then query `(Predecessor $y Jim)`. The reference materializes these via
        // `not_exist`-guarded `add-atom` (set semantics) and the query returns the
        // distinct set {Bob, Pam, Pat, Tom}. The in-MORK engine must match.
        let parent = |a: &str, b: &str| e(vec![sym("Parent"), sym(a), sym(b)]);
        let female = |a: &str| e(vec![sym("Person"), e(vec![sym("Female"), sym(a)])]);
        let male = |a: &str| e(vec![sym("Person"), e(vec![sym("Male"), sym(a)])]);
        let facts = vec![
            parent("Tom", "Bob"), parent("Pam", "Bob"), parent("Tom", "Liz"),
            parent("Bob", "Ann"), parent("Bob", "Pat"), parent("Pat", "Jim"),
            parent("Jim", "Lil"),
            female("Pam"), female("Liz"), female("Ann"), female("Lil"),
            male("Tom"), male("Bob"), male("Pat"), male("Jim"),
        ];
        let rules = vec![
            // rule1: (Parent x y) -> (Predecessor x y)
            RelRule {
                body: vec![e(vec![sym("Parent"), v("x"), v("y")])],
                head: e(vec![sym("Predecessor"), v("x"), v("y")]),
            },
            // rule2: (, (Parent x y) (Predecessor y z)) -> (Predecessor x z)
            RelRule {
                body: vec![
                    e(vec![sym("Parent"), v("x"), v("y")]),
                    e(vec![sym("Predecessor"), v("y"), v("z")]),
                ],
                head: e(vec![sym("Predecessor"), v("x"), v("z")]),
            },
            // rule3: (, (Predecessor y z) (Person (Female y))) -> (FemPredecessor y z)
            RelRule {
                body: vec![
                    e(vec![sym("Predecessor"), v("y"), v("z")]),
                    e(vec![sym("Person"), e(vec![sym("Female"), v("y")])]),
                ],
                head: e(vec![sym("FemPredecessor"), v("y"), v("z")]),
            },
        ];
        let all = forward_chain(&facts, &rules, &Budget::unbounded()).expect("supported");

        let mut preds: Vec<String> = all
            .iter()
            .filter_map(|a| match a {
                Atom::Expression(ex) => {
                    let cs = ex.children();
                    if cs.len() == 3 && cs[0] == sym("Predecessor") && cs[2] == sym("Jim") {
                        Some(cs[1].to_string())
                    } else {
                        None
                    }
                }
                _ => None,
            })
            .collect();
        preds.sort();
        assert_eq!(preds, vec!["Bob", "Pam", "Pat", "Tom"], "ancestors of Jim");

        // FemPredecessor of Jim = female ancestors = {Pam} (distinct).
        let mut fem: Vec<String> = all
            .iter()
            .filter_map(|a| match a {
                Atom::Expression(ex) => {
                    let cs = ex.children();
                    if cs.len() == 3 && cs[0] == sym("FemPredecessor") && cs[2] == sym("Jim") {
                        Some(cs[1].to_string())
                    } else {
                        None
                    }
                }
                _ => None,
            })
            .collect();
        fem.sort();
        assert_eq!(fem, vec!["Pam"], "female ancestors of Jim");
    }

    #[test]
    fn forward_chain_declines_schematic_proof_facts() {
        // Boundary: routing `chaining.metamath.pc_forward` through the relational
        // engine is a NO-GO, pinned here.
        //
        // pc_forward's seed `belief`/`rule` atoms are *schematic* -- they carry
        // free type variables (axiom/rule schemas), e.g.
        //   (rule   (: ax-mp (-> (Imp $a $b) $a $b)))
        //   (belief (: ax-1  (Imp $a (Imp $b $a))))
        // and `fwave` joins two beliefs through the rule by *unifying* their
        // schematic types, producing further schematic beliefs. `forward_chain`
        // is GROUND-only by construction (a fact with variables -> `None`, the
        // `if !vars.is_empty()` guard), and MORK's `PathMap` closure stores ground
        // byte-paths. So pc_forward cannot be ingested by the relational engine --
        // it is the metamath schematic-proof-closure regime, not ground relational
        // closure. This test pins that fact: even the "compatible-looking" RelRule
        // is rejected because the seed facts are not ground.
        let imp = |a: Atom, b: Atom| e(vec![sym("Imp"), a, b]);
        let belief = |name: &str, ty: Atom| e(vec![sym("belief"), e(vec![sym(":"), sym(name), ty])]);
        let facts = vec![
            // (rule (: ax-mp (-> (Imp $a $b) $a $b)))
            e(vec![
                sym("rule"),
                e(vec![sym(":"), sym("ax-mp"),
                    e(vec![sym("->"), imp(v("a"), v("b")), v("a"), v("b")])]),
            ]),
            belief("ax-1", imp(v("a"), imp(v("b"), v("a")))),
        ];
        // The "binary join of two beliefs through a rule" RelRule the plan posited.
        let rules = vec![RelRule {
            body: vec![
                e(vec![sym("belief"), e(vec![sym(":"), v("x1"), v("a1")])]),
                e(vec![sym("belief"), e(vec![sym(":"), v("x2"), v("a2")])]),
                e(vec![sym("rule"), e(vec![sym(":"), v("f"),
                    e(vec![sym("->"), v("a1"), v("a2"), v("b")])])]),
            ],
            head: e(vec![sym("belief"), e(vec![sym(":"),
                e(vec![v("f"), v("x1"), v("x2")]), v("b")])]),
        }];
        // Ground-only engine: schematic seed facts -> deopt (None), never a wrong
        // (under-unified) closure.
        assert!(
            forward_chain(&facts, &rules, &Budget::unbounded()).is_none(),
            "forward_chain must decline schematic (variable-bearing) facts -- pc_forward \
             is schematic-proof closure, outside the ground relational fragment"
        );
    }

    #[test]
    fn forward_chain_transitive_closure_complete() {
        // Semi-naive must reach every transitive layer: closure of a chain
        // n0->n1->...->nk is all (R ni nj) with i<j. A missed delta round would
        // drop the deeper pairs.
        let k = 7usize;
        let node = |i: usize| Atom::sym(&format!("n{i}"));
        let facts: Vec<Atom> = (0..k)
            .map(|i| e(vec![sym("R"), node(i), node(i + 1)]))
            .collect();
        let rules = vec![RelRule {
            body: vec![
                e(vec![sym("R"), v("x"), v("y")]),
                e(vec![sym("R"), v("y"), v("z")]),
            ],
            head: e(vec![sym("R"), v("x"), v("z")]),
        }];
        let all = forward_chain(&facts, &rules, &Budget::unbounded()).expect("supported");

        let mut pairs = 0usize;
        for i in 0..=k {
            for j in (i + 1)..=k {
                let want = e(vec![sym("R"), node(i), node(j)]);
                assert!(all.contains(&want), "missing closure pair (R n{i} n{j})");
                pairs += 1;
            }
        }
        // Exactly the i<j closure pairs (no spurious facts).
        let r_facts = all
            .iter()
            .filter(|a| matches!(a, Atom::Expression(ex) if ex.children().first() == Some(&sym("R"))))
            .count();
        assert_eq!(r_facts, pairs, "closure is exactly the i<j pairs");
    }

    #[test]
    fn forward_chain_rejects_unsafe_rule() {
        // Head variable `z` not bound by the body -> non-range-restricted -> None.
        let rules = vec![RelRule {
            body: vec![e(vec![sym("P"), v("x")])],
            head: e(vec![sym("Q"), v("x"), v("z")]),
        }];
        assert!(forward_chain(&[e(vec![sym("P"), sym("a")])], &rules, &Budget::unbounded()).is_none());
    }

    // --- valued forward chaining (truth-carrying closure) -------------------

    #[test]
    fn forward_chain_valued_closes_diamond_with_truth() {
        // Diamond: Edge a->b->d and a->c->d. Lift base edges into beliefs, then
        // deduce by extending a belief with a base edge. The statement set closes
        // to {a-b, b-d, a-c, c-d, a-d}; (Inheritance a d) is derived along both
        // paths, so two beliefs for it (distinct truths) coexist.
        let stv = |f: i64, c: i64| e(vec![sym("stv"), Atom::value(f), Atom::value(c)]);
        let inh = |a: &str, b: &str| e(vec![sym("Inheritance"), sym(a), sym(b)]);
        let belief = |a: &str, b: &str, t: Atom| e(vec![sym("Belief"), inh(a, b), t]);
        let facts = vec![
            e(vec![sym("Edge"), sym("a"), sym("b"), stv(1, 9)]),
            e(vec![sym("Edge"), sym("b"), sym("d"), stv(1, 9)]),
            e(vec![sym("Edge"), sym("a"), sym("c"), stv(1, 8)]),
            e(vec![sym("Edge"), sym("c"), sym("d"), stv(1, 9)]),
        ];
        let rules = vec![
            // lift: (Edge a b $t) -> (Belief (Inheritance a b) $t)   [identity truth]
            ValuedRule {
                body: vec![e(vec![sym("Edge"), v("a"), v("b"), v("t")])],
                head: e(vec![sym("Belief"), e(vec![sym("Inheritance"), v("a"), v("b")]), v("t")]),
                truth_var: "t".to_string(),
                truth_expr: v("t"),
            },
            // deduce: (, (Belief (Inheritance a b) $tab) (Edge b c $tbc))
            //         -> (Belief (Inheritance a c) (Deduct $tab $tbc))
            ValuedRule {
                body: vec![
                    e(vec![sym("Belief"), e(vec![sym("Inheritance"), v("a"), v("b")]), v("tab")]),
                    e(vec![sym("Edge"), v("b"), v("c"), v("tbc")]),
                ],
                head: e(vec![sym("Belief"), e(vec![sym("Inheritance"), v("a"), v("c")]), v("th")]),
                truth_var: "th".to_string(),
                truth_expr: e(vec![sym("Deduct"), v("tab"), v("tbc")]),
            },
        ];
        // truth_eval: identity for a bare stv; for (Deduct t1 t2) return a marker
        // truth so beliefs of the same statement-from-different-paths stay distinct
        // only by what the marker encodes (here we tag with the second hop's conf).
        let truth_eval = |a: &Atom| -> Option<Atom> {
            match a {
                Atom::Expression(ex) if ex.children().first() == Some(&sym("Deduct")) => {
                    // (Deduct (stv f1 c1) (stv f2 c2)) -> (stv 1 (min c1 c2)) marker
                    Some(e(vec![sym("stv"), Atom::value(1i64), Atom::value(7i64)]))
                }
                other => Some(other.clone()),
            }
        };
        let all = forward_chain_valued(&facts, &rules, &truth_eval, &Budget::unbounded())
            .expect("supported");

        // Every base edge lifted to a belief.
        assert!(all.contains(&belief("a", "b", stv(1, 9))));
        assert!(all.contains(&belief("c", "d", stv(1, 9))));
        // (Inheritance a d) derived (deduced truth marker).
        let ad = belief("a", "d", e(vec![sym("stv"), Atom::value(1i64), Atom::value(7i64)]));
        assert!(all.contains(&ad), "a->d belief derived; got {all:?}");
        // (Inheritance b c) is NOT derivable (no path).
        assert!(!all.iter().any(|x| *x == belief("b", "c", stv(1, 9))));
    }

    #[test]
    fn forward_chain_incremental_equals_from_scratch() {
        // Close a chain k0->..->k6, then add the edge k6->k7 incrementally; the
        // result must equal a from-scratch closure over all 7 edges.
        let edge = |a: usize, b: usize| e(vec![sym("edge"), sym(&format!("k{a}")), sym(&format!("k{b}"))]);
        let rules = vec![
            RelRule { body: vec![e(vec![sym("edge"), v("x"), v("y")])], head: e(vec![sym("reach"), v("x"), v("y")]) },
            RelRule {
                body: vec![e(vec![sym("reach"), v("x"), v("z")]), e(vec![sym("edge"), v("z"), v("y")])],
                head: e(vec![sym("reach"), v("x"), v("y")]),
            },
        ];
        let base: Vec<Atom> = (0..6).map(|i| edge(i, i + 1)).collect();
        let prior = forward_chain(&base, &rules, &Budget::unbounded()).expect("base closure");

        let added = vec![edge(6, 7)];
        let incr = forward_chain_incremental(&prior, &added, &rules, &Budget::unbounded()).expect("incremental");

        let mut full_base = base.clone();
        full_base.extend(added.clone());
        let scratch = forward_chain(&full_base, &rules, &Budget::unbounded()).expect("full closure");

        let norm = |v: &[Atom]| {
            let mut s: Vec<String> = v.iter().map(|a| a.to_string()).collect();
            s.sort();
            s.dedup();
            s
        };
        assert_eq!(norm(&incr), norm(&scratch), "incremental closure must equal from-scratch");
        // The new node k7 is reachable from every k0..k6 (7 new reach pairs).
        assert!(norm(&incr).iter().any(|a| a == "(reach k0 k7)"));
    }

    #[test]
    fn forward_chain_revised_pools_two_paths_into_higher_confidence() {
        // Diamond: a->b->d and a->c->d (no direct a->d). (Inheritance a d) has two
        // distinct derivations whose evidence is *revised* into one belief whose
        // confidence exceeds either single path's deduction confidence.
        let stv = |f: f64, c: f64| e(vec![sym("stv"), Atom::value(f), Atom::value(c)]);
        let parse_stv = |a: &Atom| -> Option<(f64, f64)> {
            if let Atom::Expression(ex) = a {
                let cs = ex.children();
                if cs.len() == 3 && cs[0] == sym("stv") {
                    return Some((cs[1].to_string().parse().ok()?, cs[2].to_string().parse().ok()?));
                }
            }
            None
        };
        let edges = vec![
            (sym("a"), sym("b"), stv(0.9, 0.9)),
            (sym("b"), sym("d"), stv(0.9, 0.9)),
            (sym("a"), sym("c"), stv(0.8, 0.8)),
            (sym("c"), sym("d"), stv(0.9, 0.9)),
        ];
        let eval = |a: &Atom| -> Option<Atom> {
            let Atom::Expression(ex) = a else { return None };
            let cs = ex.children();
            let (f1, c1) = parse_stv(&cs[1])?;
            let (f2, c2) = parse_stv(&cs[2])?;
            match &cs[0] {
                x if *x == sym("Truth_Deduction") => Some(stv(f1 * f2, f1 * f2 * c1 * c2)),
                x if *x == sym("Truth_Revision") => {
                    let (w1, w2) = (c1 / (1.0 - c1), c2 / (1.0 - c2));
                    let w = w1 + w2;
                    Some(stv(
                        ((w1 * f1 + w2 * f2) / w).min(1.0),
                        (w / (w + 1.0)).max(c1).max(c2).min(0.99),
                    ))
                }
                _ => None,
            }
        };
        let out = forward_chain_revised(
            &edges,
            "Truth_Deduction",
            "Truth_Revision",
            &eval,
            &Budget::unbounded(),
        )
        .expect("supported");

        let ad = out
            .iter()
            .find(|(a, c, _)| *a == sym("a") && *c == sym("d"))
            .map(|(_, _, tv)| parse_stv(tv).unwrap())
            .expect("(a,d) revised belief derived");
        // Single best path a-b-d deduction confidence is 0.81*0.81 = 0.6561; pooling
        // the second path's evidence must raise it.
        assert!(ad.1 > 0.6561, "revised confidence {} should exceed single-path 0.6561", ad.1);
        // (b,c) is not derivable (no path).
        assert!(!out.iter().any(|(a, c, _)| *a == sym("b") && *c == sym("c")));
    }

    // --- general tabling -----------------------------------------------------

    fn tab_names(out: Option<Vec<Atom>>) -> Vec<String> {
        let mut v: Vec<String> = out.expect("supported").into_iter().map(|a| a.to_string()).collect();
        v.sort();
        v.dedup();
        v
    }

    #[test]
    fn tabled_query_reachability_subsumes_closure() {
        // (= (reach $x) $x) ; (= (reach $x) (match &self (edge $x $y) (reach $y)))
        let edge = |a: &str, b: &str| e(vec![sym("edge"), sym(a), sym(b)]);
        let facts = vec![edge("k0", "k1"), edge("k0", "k2"), edge("k1", "k2"), edge("k2", "k3")];
        let rules = vec![
            TabRule { pred: "reach".into(), params: vec![v("x")], body: TabBody::Answer(v("x")) },
            TabRule {
                pred: "reach".into(),
                params: vec![v("x")],
                body: TabBody::Match {
                    pats: vec![e(vec![sym("edge"), v("x"), v("y")])],
                    cont: Box::new(TabBody::TailCall { pred: "reach".into(), args: vec![v("y")] }),
                },
            },
        ];
        let out = tabled_query(&rules, "reach", &[sym("k0")], &facts, &Budget::unbounded());
        assert_eq!(tab_names(out), vec!["k0", "k1", "k2", "k3"]);
    }

    #[test]
    fn tabled_query_handles_conjunctive_body() {
        // (= (r $x) (match &self (, (edge $x $y) (link $y $z)) (r $z))) with link identity.
        let edge = |a: &str, b: &str| e(vec![sym("edge"), sym(a), sym(b)]);
        let link = |a: &str| e(vec![sym("link"), sym(a), sym(a)]);
        let mut facts = vec![edge("k0", "k1"), edge("k0", "k2"), edge("k1", "k3"), edge("k2", "k3")];
        facts.extend(["k0", "k1", "k2", "k3"].iter().map(|n| link(n)));
        let rules = vec![
            TabRule { pred: "r".into(), params: vec![v("x")], body: TabBody::Answer(v("x")) },
            TabRule {
                pred: "r".into(),
                params: vec![v("x")],
                body: TabBody::Match {
                    pats: vec![e(vec![sym("edge"), v("x"), v("y")]), e(vec![sym("link"), v("y"), v("z")])],
                    cont: Box::new(TabBody::TailCall { pred: "r".into(), args: vec![v("z")] }),
                },
            },
        ];
        let out = tabled_query(&rules, "r", &[sym("k0")], &facts, &Budget::unbounded());
        assert_eq!(tab_names(out), vec!["k0", "k1", "k2", "k3"]);
    }

    #[test]
    fn tabled_query_handles_mutual_recursion() {
        // rp steps via e1 into rq; rq via e2 into rp.
        let e1 = |a: &str, b: &str| e(vec![sym("e1"), sym(a), sym(b)]);
        let e2 = |a: &str, b: &str| e(vec![sym("e2"), sym(a), sym(b)]);
        let facts = vec![e1("k0", "k1"), e2("k1", "k2"), e1("k2", "k3"), e2("k0", "k2")];
        let rp = |body| TabRule { pred: "rp".into(), params: vec![v("x")], body };
        let rq = |body| TabRule { pred: "rq".into(), params: vec![v("x")], body };
        let rules = vec![
            rp(TabBody::Answer(v("x"))),
            rp(TabBody::Match {
                pats: vec![e(vec![sym("e1"), v("x"), v("y")])],
                cont: Box::new(TabBody::TailCall { pred: "rq".into(), args: vec![v("y")] }),
            }),
            rq(TabBody::Answer(v("x"))),
            rq(TabBody::Match {
                pats: vec![e(vec![sym("e2"), v("x"), v("y")])],
                cont: Box::new(TabBody::TailCall { pred: "rp".into(), args: vec![v("y")] }),
            }),
        ];
        // rp(k0): k0; ->e1 k1 -> rq(k1): k1; ->e2 k2 -> rp(k2): k2; ->e1 k3 -> rq(k3): k3.
        let out = tabled_query(&rules, "rp", &[sym("k0")], &facts, &Budget::unbounded());
        assert_eq!(tab_names(out), vec!["k0", "k1", "k2", "k3"]);
    }

    #[test]
    fn tabled_query_deopts_on_free_var_answer() {
        // A base rule whose answer template has a variable not bound by the head.
        let rules = vec![TabRule {
            pred: "p".into(),
            params: vec![v("x")],
            body: TabBody::Answer(v("free")),
        }];
        assert!(tabled_query(&rules, "p", &[sym("k0")], &[], &Budget::unbounded()).is_none());
    }

    // Shared NAL truth helpers for the stamped-revision tests.
    fn nal_stv(f: f64, c: f64) -> Atom {
        e(vec![sym("stv"), Atom::value(f), Atom::value(c)])
    }
    fn nal_parse_stv(a: &Atom) -> Option<(f64, f64)> {
        if let Atom::Expression(ex) = a {
            let cs = ex.children();
            if cs.len() == 3 && cs[0] == sym("stv") {
                return Some((cs[1].to_string().parse().ok()?, cs[2].to_string().parse().ok()?));
            }
        }
        None
    }
    fn nal_eval(a: &Atom) -> Option<Atom> {
        let Atom::Expression(ex) = a else { return None };
        let cs = ex.children();
        let (f1, c1) = nal_parse_stv(&cs[1])?;
        let (f2, c2) = nal_parse_stv(&cs[2])?;
        match &cs[0] {
            x if *x == sym("Truth_Deduction") => Some(nal_stv(f1 * f2, f1 * f2 * c1 * c2)),
            x if *x == sym("Truth_Revision") => {
                let (w1, w2) = (c1 / (1.0 - c1), c2 / (1.0 - c2));
                let w = w1 + w2;
                Some(nal_stv(((w1 * f1 + w2 * f2) / w).min(1.0), (w / (w + 1.0)).max(c1).max(c2).min(0.99)))
            }
            _ => None,
        }
    }
    fn ad_conf(out: &[(Atom, Atom, Atom)], a: &str, c: &str) -> Option<f64> {
        out.iter()
            .find(|(x, y, _)| *x == sym(a) && *y == sym(c))
            .and_then(|(_, _, tv)| nal_parse_stv(tv))
            .map(|(_, c)| c)
    }

    #[test]
    fn forward_chain_revised_multiway_disjoint_folds_n_in_canonical_order() {
        // Three edge-disjoint paths a->m_i->z (distinct confidences). All three
        // derivations of (a,z) pool (disjoint stamps); the engine folds them in
        // ascending-confidence order, which must equal a manual ascending fold.
        let edges = vec![
            (sym("a"), sym("m1"), nal_stv(1.0, 0.89)),
            (sym("m1"), sym("z"), nal_stv(1.0, 0.9)),
            (sym("a"), sym("m2"), nal_stv(1.0, 0.88)),
            (sym("m2"), sym("z"), nal_stv(1.0, 0.9)),
            (sym("a"), sym("m3"), nal_stv(1.0, 0.87)),
            (sym("m3"), sym("z"), nal_stv(1.0, 0.9)),
        ];
        let out = forward_chain_revised(&edges, "Truth_Deduction", "Truth_Revision", &nal_eval, &Budget::unbounded()).expect("supported");
        // Manual ascending-confidence fold of the three deductions.
        let d = |c: f64| nal_eval(&e(vec![sym("Truth_Deduction"), nal_stv(1.0, c), nal_stv(1.0, 0.9)])).unwrap();
        let rev = |x: Atom, y: Atom| nal_eval(&e(vec![sym("Truth_Revision"), x, y])).unwrap();
        let expected = nal_parse_stv(&rev(rev(d(0.87), d(0.88)), d(0.89))).unwrap().1;
        let got = ad_conf(&out, "a", "z").expect("(a,z) derived");
        assert!((got - expected).abs() < 1e-12, "multiway fold {got} != canonical {expected}");
        // Pooling 3 independent paths exceeds any single path's deduction conf.
        assert!(got > 0.801, "3-way pooled conf {got} should exceed a single path");
    }

    #[test]
    fn forward_chain_revised_shared_evidence_not_double_counted() {
        // Two paths a->m->p->z and a->m->q->z share the first edge a->m, so their
        // stamps overlap on `a|m` and are NOT pooled -- the engine keeps the single
        // (lower-confidence) derivation, never the over-confident pooled value.
        let edges = vec![
            (sym("a"), sym("m"), nal_stv(1.0, 0.9)),
            (sym("m"), sym("p"), nal_stv(1.0, 0.89)),
            (sym("p"), sym("z"), nal_stv(1.0, 0.9)),
            (sym("m"), sym("q"), nal_stv(1.0, 0.88)),
            (sym("q"), sym("z"), nal_stv(1.0, 0.9)),
        ];
        let out = forward_chain_revised(&edges, "Truth_Deduction", "Truth_Revision", &nal_eval, &Budget::unbounded()).expect("supported");
        let got = ad_conf(&out, "a", "z").expect("(a,z) derived");
        // The two paths share a->m, so they are not pooled; the highest-confidence
        // one is kept: via p = 0.9 * 0.89 * 0.9 = 0.7209 (not the over-pooled value).
        let single = 0.9 * 0.89 * 0.9;
        assert!((got - single).abs() < 1e-12, "shared-evidence conf {got} should be the single kept (best) path {single}, not pooled");
    }

    #[test]
    fn forward_chain_revised_cyclic_converges_without_inflation() {
        // A 2-cycle a<->b plus edges to z. The stamped fixpoint converges (a
        // self-overlapping re-derivation is not re-pooled); the reference's
        // recursive `rb` would not terminate.
        let edges = vec![
            (sym("a"), sym("b"), nal_stv(1.0, 0.9)),
            (sym("b"), sym("a"), nal_stv(1.0, 0.9)),
            (sym("a"), sym("z"), nal_stv(1.0, 0.9)),
            (sym("b"), sym("z"), nal_stv(1.0, 0.8)),
        ];
        let out = forward_chain_revised(&edges, "Truth_Deduction", "Truth_Revision", &nal_eval, &Budget::unbounded()).expect("converges");
        let got = ad_conf(&out, "a", "z").expect("(a,z) derived");
        // Bounded (clamped <= 0.99); no unbounded inflation from re-pooling the cycle.
        assert!(got > 0.0 && got <= 0.99, "cyclic (a,z) conf {got} should be bounded");
    }

    #[test]
    fn forward_chain_valued_deopts_when_truth_eval_declines() {
        let facts = vec![e(vec![sym("Edge"), sym("a"), sym("b"), sym("t0")])];
        let rules = vec![ValuedRule {
            body: vec![e(vec![sym("Edge"), v("a"), v("b"), v("t")])],
            head: e(vec![sym("Belief"), e(vec![sym("Inheritance"), v("a"), v("b")]), v("t")]),
            truth_var: "t".to_string(),
            truth_expr: v("t"),
        }];
        let decline = |_: &Atom| None;
        assert!(forward_chain_valued(&facts, &rules, &decline, &Budget::unbounded()).is_none());
    }
}
