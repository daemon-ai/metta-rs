//! Compile pure `(= lhs rhs)` equations to self-driving MORK exec-records and
//! reduce in the kernel via one **uniform normalize-then-apply evaluator**
//! (Phase 10.3c). This subsumes the earlier top-level (`eval`) and relational
//! (`goal`/`result`/`waiting`) schemes.
//!
//! Hyperon evaluates untyped expressions to normal form *bottom-up*: each child
//! of `(h c1..cn)` is reduced, the tuple is rebuilt, rules are applied to the
//! normalized term, and the reduct is re-evaluated (`interpret_tuple` ->
//! `metta_call`). The reducer mirrors this with these derived predicates in a
//! scratch [`KernelSpace`]:
//!
//! - `(goal S)` -- evaluate subject `S` (set-deduped; results carry provenance).
//! - `(wnorm S)` -- continuation: `S`'s children are being normalized.
//! - `(redex G T P)` -- `G` normalized to `T` via provenance `P`; ready to apply.
//! - `(awaiting G RHS P rN)` -- rule `rN` fired on `G`; awaiting `RHS`'s result.
//! - `(result S P A)` -- `S` evaluates to answer `A` via derivation provenance `P`
//!   (per-derivation `P` keeps multiplicity on the set-like `PathMap`; distinct
//!   combinations of child results are distinct paths -> cartesian multiplicity).
//!
//! Step families (promoted by the shared `bc0` driver):
//! - normalize (generic, per arity `k`): `(goal (c1..ck)) -> (goal c1)..(goal ck)
//!   (wnorm (c1..ck))`; combine `(wnorm (c1..ck)) (result c1 p1 r1)..(result ck pk
//!   rk) -> (redex (c1..ck) (r1..rk) (pn p1..pk))`.
//! - apply (per rule `rN = (= lhs rhs)`): `(redex $g lhs $p) -> (goal rhs)
//!   (awaiting $g rhs $p rN)`; combine `(awaiting $g $rhs $p rN) (result $rhs $q
//!   $v) -> (result $g (pc rN $p $q) $v)`.
//! - leaves and NotReducible are injected from Rust between pump rounds: a
//!   symbol/grounded goal `(goal s)` -> `(redex s s pl)`, and a `(redex g t p)`
//!   whose `t` matches no rule LHS -> `(result g p t)` (the term is its own
//!   result, matching Hyperon's `NotReducible`).
//!
//! Seed `(goal input)`; pump to a fixpoint over the non-`exec` fact set; extract
//! every `(result input P A)` (distinct `P` -> multiplicity). Deopts: grounded
//! *execution* (10.4), oversize, budget. Only built with the `reducer` feature.

use std::collections::HashSet;

use hyperon_atom::matcher::match_atoms;
use hyperon_atom::{Atom, VariableAtom};
use mork_expr::{byte_item, item_byte, Tag};

use crate::codec;
use crate::grounded::GroundedRegistry;
use crate::kernel_adapter::{exec, expr, new_var, symbol, var_ref, KernelSpace, MAX_TAG_VALUE};
use crate::reducer::{Budget, DeoptReason, HostCall, HostOutcome, SpaceOp};

/// Reserved provenance leaf for a value (symbol/grounded) evaluating to itself.
const PROV_LEAF: &str = "pl";

/// Outcome of attempting a compiled reduction.
#[derive(Debug)]
pub enum ReduceOutcome {
    /// Reduced in the kernel to this result multiset, with deferred space
    /// mutations to commit atomically (empty for pure reductions).
    Reduced { results: Vec<Atom>, delta: Vec<SpaceOp> },
    /// Not handled by the compiled path; the caller must use the reference.
    Deopt(DeoptReason),
}

/// A compiled pure-equality program for the uniform evaluator.
pub struct MorkProgram {
    /// `(lhs, rhs)` of each equation, kept for the reducibility test.
    rules: Vec<(Atom, Atom)>,
    /// Whether the program is compilable (pure; else `reduce` deopts).
    supported: bool,
    /// Grounded values interned while encoding rules (cloned per `reduce`).
    registry: GroundedRegistry,
    /// Per-rule apply + await step facts (input-independent).
    rule_facts: Vec<Vec<u8>>,
    /// Precomputed generic normalize + wnorm step facts for arity `1..=max_rule_arity`
    /// (input-independent), so `reduce` does not re-encode them each call.
    normalize_facts: Vec<Vec<u8>>,
    /// Max expression arity across the rules (the precomputed normalize coverage).
    max_rule_arity: usize,
    /// Encoded self-perpetuating driver exec.
    driver: Vec<u8>,
    /// Whether any rule's RHS calls a defined head (structural recursion/descent).
    /// The tier policy (T0) uses this to keep fine-grained recursion off the
    /// in-MORK path, where it is prohibitively slow (Sec 13.2).
    recursive: bool,
}

impl MorkProgram {
    /// Compile equations `(lhs, rhs)`. Always succeeds; an unsupported program
    /// is recorded so `reduce` deopts.
    pub fn compile(equations: &[(Atom, Atom)]) -> Self {
        // Grounded ops are no longer rejected at compile time: they are handled
        // at the grounded redex via the host policy during `reduce` (Phase 10.4).
        let mut registry = GroundedRegistry::new();
        let mut rule_facts = Vec::new();
        let mut max_rule_arity = 0usize;
        let mut supported = true;

        for (i, (lhs, rhs)) in equations.iter().enumerate() {
            max_rule_arity = max_rule_arity.max(max_expr_arity(lhs)).max(max_expr_arity(rhs));
            match compile_apply_rule(i, lhs, rhs, &mut registry) {
                Ok(mut facts) => rule_facts.append(&mut facts),
                Err(_) => {
                    supported = false;
                    break;
                }
            }
        }

        // Precompute the generic normalize/wnorm facts once (no grounded -> the
        // registry is unchanged); `reduce` reuses them instead of re-encoding.
        let mut normalize_facts = Vec::new();
        if supported {
            for arity in 1..=max_rule_arity {
                match compile_normalize(arity, &mut registry) {
                    Ok(mut facts) => normalize_facts.append(&mut facts),
                    Err(_) => {
                        supported = false;
                        break;
                    }
                }
            }
        }

        Self {
            rules: equations.to_vec(),
            supported,
            registry,
            rule_facts,
            normalize_facts,
            max_rule_arity,
            driver: build_driver(),
            recursive: program_is_recursive(equations),
        }
    }

    /// Whether the program contains structural recursion/descent (a rule whose
    /// RHS calls a defined head). The tier policy keeps such programs off the
    /// in-MORK path beyond shallow inputs.
    pub fn has_recursive_rules(&self) -> bool {
        self.recursive
    }

    /// Reduce `expr_atom` in the kernel, or deopt. `budget.max_steps` caps the
    /// total `metta_calculus` steps before giving up (deopt). `host` decides how
    /// grounded ops are handled (pure execution, deferred effects, or deopt).
    pub fn reduce(&self, expr_atom: &Atom, budget: &Budget, host: &dyn HostCall) -> ReduceOutcome {
        if !self.supported {
            return ReduceOutcome::Deopt(DeoptReason::NotCompiledYet);
        }

        // Encode the (ground) query into a clone of the rule registry.
        let mut registry = self.registry.clone();
        let mut seed_bytes = Vec::new();
        let mut vars = Vec::new();
        if codec::encode_zero_based_into(expr_atom, &mut seed_bytes, &mut vars, &mut registry).is_err() {
            return ReduceOutcome::Deopt(DeoptReason::Oversize);
        }
        if !vars.is_empty() {
            return ReduceOutcome::Deopt(DeoptReason::Unsupported("query has variables".into()));
        }

        // Normalize rules must cover every expression arity reachable during
        // reduction: rule arities (reducts) and input arities (and any value
        // substituted in is bounded by these).
        let k = self.max_rule_arity.max(max_expr_arity(expr_atom));
        if k > MAX_TAG_VALUE {
            return ReduceOutcome::Deopt(DeoptReason::Oversize);
        }

        let mut kernel = KernelSpace::new();
        for fact in self.rule_facts.iter().chain(self.normalize_facts.iter()) {
            kernel.insert_encoded(fact);
        }
        // Extra normalize facts only for arities beyond the precomputed coverage
        // (a larger input than any rule expression).
        for arity in (self.max_rule_arity + 1)..=k {
            match compile_normalize(arity, &mut registry) {
                Ok(facts) => {
                    for f in &facts {
                        kernel.insert_encoded(f);
                    }
                }
                Err(_) => return ReduceOutcome::Deopt(DeoptReason::Oversize),
            }
        }
        kernel.insert_encoded(&self.driver);
        kernel.insert_encoded(&expr(&[&symbol("goal"), &seed_bytes]));

        let chunk = ((self.rule_facts.len() + k) as u64 * 4 + 64).max(64);
        let mut delta: Vec<SpaceOp> = Vec::new();
        // `seen` makes injection incremental: each fact (leaf goal / redex) is
        // decoded and processed at most once across the whole reduction, so the
        // pump's Rust work is O(new facts), not O(all facts) per round.
        let mut seen: HashSet<Vec<u8>> = HashSet::new();
        let exec_pfx = exec_prefix();
        let mut total = 0u64;
        loop {
            // Wall-clock deadline backstop (T0): abort any reduction that runs
            // long instead of grinding to the step cap (Sec 13.2: fine-grained
            // recursion completed within max_steps yet took seconds).
            if let Some(deadline) = budget.deadline {
                if std::time::Instant::now() >= deadline {
                    crate::counters::record_deadline_deopt();
                    return ReduceOutcome::Deopt(DeoptReason::Unsupported(
                        "reduction deadline exceeded".into(),
                    ));
                }
            }
            // One enumeration per round, shared by the stability count and inject.
            let paths = kernel.paths();
            let before = paths.iter().filter(|p| !p.starts_with(&exec_pfx)).count();
            if let Err(reason) =
                self.inject(&paths, &mut kernel, host, &mut registry, &mut delta, &mut seen)
            {
                return ReduceOutcome::Deopt(reason);
            }
            {
                let _t = crate::counters::enter(crate::counters::Phase::Pump);
                kernel.run(&Budget { max_steps: chunk, max_results: usize::MAX, deadline: None });
            }
            total += chunk;
            let after = fact_count(&kernel);
            // `before` is pre-inject, `after` is post inject+run: equal iff this
            // round added no fact at all (injection and the kernel both idle).
            if after == before {
                break;
            }
            if total > budget.max_steps {
                return ReduceOutcome::Deopt(DeoptReason::Unsupported(
                    "reduction budget exceeded".into(),
                ));
            }
        }
        match self.extract(&kernel, &seed_bytes, expr_atom, &registry) {
            Ok(results) => ReduceOutcome::Reduced { results, delta },
            Err(reason) => ReduceOutcome::Deopt(reason),
        }
    }

    /// Inject the Rust-side transitions for facts not yet `seen` (incremental):
    /// - a symbol/grounded `(goal s)` -> `(redex s s pl)` (a leaf normalizes to
    ///   itself);
    /// - a `(redex g t p)` whose `t` matches no rule LHS -> `(result g p t)`
    ///   (NotReducible: the term is its own result);
    /// - a grounded `(redex g (op v..) p)` -> the `host` policy (pure result,
    ///   deferred effect, no-reduce, or deopt).
    ///
    /// `paths` is the round's single trie materialization. Each leaf goal /
    /// redex is decoded and processed at most once (tracked in `seen`), so the
    /// expensive decode/encode work is O(new facts) across the whole reduction.
    /// Inserts reuse stored byte-spans (never re-encode terms), so grounded
    /// values keep their interned identity. `Err` deopts the whole reduction.
    fn inject(
        &self,
        paths: &[Vec<u8>],
        kernel: &mut KernelSpace,
        host: &dyn HostCall,
        registry: &mut GroundedRegistry,
        delta: &mut Vec<SpaceOp>,
        seen: &mut HashSet<Vec<u8>>,
    ) -> Result<(), DeoptReason> {
        let goal_pfx = goal_prefix();
        let redex_pfx = redex_prefix();
        let mut to_insert: Vec<Vec<u8>> = Vec::new();
        let leaf = symbol(PROV_LEAF);
        let redex_sym = symbol("redex");
        let result_sym = symbol("result");

        for path in paths {
            if let Some(s_bytes) = path.strip_prefix(goal_pfx.as_slice()) {
                // A leaf subject is encoded as a `SymbolSize` (symbol or grounded
                // sentinel); an expression starts with an `Arity` tag and is
                // normalized by the kernel rules instead.
                if !matches!(s_bytes.first().map(|b| byte_item(*b)), Some(Tag::SymbolSize(_))) {
                    continue;
                }
                if !seen.insert(path.clone()) {
                    continue;
                }
                to_insert.push(expr(&[&redex_sym, s_bytes, s_bytes, &leaf]));
                continue;
            }
            let Some(rest) = path.strip_prefix(redex_pfx.as_slice()) else { continue };
            if !seen.insert(path.clone()) {
                continue;
            }
            // rest = G ++ T ++ P
            let Some(glen) = span_len(rest, 0) else { continue };
            let Some(tlen) = span_len(rest, glen) else { continue };
            let g_bytes = &rest[..glen];
            let t_bytes = &rest[glen..glen + tlen];
            let p_bytes = &rest[glen + tlen..];
            let Ok(t) = codec::decode(t_bytes, registry) else { continue };

            // A grounded application is a host-call site.
            if let Some((op, args)) = grounded_app(&t) {
                let _t = crate::counters::enter(crate::counters::Phase::GroundedExec);
                match host.call(op, args) {
                    HostOutcome::Deopt => return Err(DeoptReason::GroundedExecution),
                    HostOutcome::NoReduce => {
                        to_insert.push(expr(&[&result_sym, g_bytes, p_bytes, t_bytes]));
                    }
                    HostOutcome::Pure(ws) => {
                        encode_host_results(&ws, g_bytes, p_bytes, registry, &mut to_insert)?;
                    }
                    HostOutcome::Effect { delta: ops, result: ws } => {
                        encode_host_results(&ws, g_bytes, p_bytes, registry, &mut to_insert)?;
                        delta.extend(ops);
                    }
                }
            } else if !self.reducible(&t) {
                to_insert.push(expr(&[&result_sym, g_bytes, p_bytes, t_bytes]));
            }
        }
        for fact in to_insert {
            kernel.insert_encoded(&fact);
        }
        Ok(())
    }

    /// Extract every `(result input P A)` answer (distinct `P` -> multiplicity).
    /// No result -> `[input]` (a fully-irreducible input is its own result).
    fn extract(
        &self,
        kernel: &KernelSpace,
        seed_bytes: &[u8],
        input: &Atom,
        registry: &GroundedRegistry,
    ) -> Result<Vec<Atom>, DeoptReason> {
        let mut subj_pfx = result_prefix();
        subj_pfx.extend_from_slice(seed_bytes);
        let mut results = Vec::new();
        for path in kernel.paths() {
            let Some(rest) = path.strip_prefix(subj_pfx.as_slice()) else {
                continue;
            };
            // rest = P ++ A; skip the provenance, decode the answer.
            let Some(plen) = span_len(rest, 0) else {
                return Err(DeoptReason::Unsupported("bad provenance span".into()));
            };
            let Ok(answer) = codec::decode(&rest[plen..], registry) else {
                return Err(DeoptReason::Unsupported("decode failed".into()));
            };
            results.push(answer);
        }
        if results.is_empty() {
            results.push(input.clone());
        }
        Ok(results)
    }

    /// Whether `e` matches some rule LHS (is a redex).
    fn reducible(&self, e: &Atom) -> bool {
        self.rules
            .iter()
            .any(|(lhs, _)| match_atoms(lhs, e).next().is_some())
    }
}

/// Compile one equation into its apply + await step facts:
/// - apply: `((step rNa) (, (redex $g lhs $p)) (, (goal rhs) (awaiting $g rhs $p rN)))`
/// - await: `((step rNw) (, (awaiting $g $rhs $p rN) (result $rhs $q $v)) (, (result $g (pc rN $p $q) $v)))`
fn compile_apply_rule(
    index: usize,
    lhs: &Atom,
    rhs: &Atom,
    registry: &mut GroundedRegistry,
) -> crate::error::Result<Vec<Vec<u8>>> {
    let rid = format!("r{index}");
    let rid_sym = Atom::sym(&rid);
    let g = fresh("__g");
    let p = fresh("__p");

    let apply = step_fact_atom(
        &format!("{rid}a"),
        &[redex_atom(&g, lhs, &p)],
        &[goal_atom(rhs), awaiting_atom(&g, rhs, &p, &rid_sym)],
        registry,
    )?;

    let rhs_v = fresh("__rhs");
    let q = fresh("__q");
    let v = fresh("__v");
    let await_fact = step_fact_atom(
        &format!("{rid}w"),
        &[awaiting_atom(&g, &rhs_v, &p, &rid_sym), result_atom(&rhs_v, &q, &v)],
        &[result_atom(&g, &prov_apply(&rid, &p, &q), &v)],
        registry,
    )?;

    Ok(vec![apply, await_fact])
}

/// Compile the generic normalize + wnorm-combine step facts for inner arity `k`.
fn compile_normalize(k: usize, registry: &mut GroundedRegistry) -> crate::error::Result<Vec<Vec<u8>>> {
    let cs: Vec<Atom> = (0..k).map(|_| fresh("__c")).collect();
    let inner = Atom::expr(cs.clone());

    // normalize: (goal inner) -> (goal c1)..(goal ck) (wnorm inner)
    let mut tpl: Vec<Atom> = cs.iter().map(goal_atom).collect();
    tpl.push(wnorm_atom(&inner));
    let norm = step_fact_atom(&format!("nrm{k}"), &[goal_atom(&inner)], &tpl, registry)?;

    // wnorm-combine: (wnorm inner) (result c1 p1 r1)..(result ck pk rk)
    //             -> (redex inner (r1..rk) (pn p1..pk))
    let ps: Vec<Atom> = (0..k).map(|_| fresh("__p")).collect();
    let rs: Vec<Atom> = (0..k).map(|_| fresh("__r")).collect();
    let mut pat: Vec<Atom> = Vec::with_capacity(k + 1);
    pat.push(wnorm_atom(&inner));
    for i in 0..k {
        pat.push(result_atom(&cs[i], &ps[i], &rs[i]));
    }
    let norm_term = Atom::expr(rs.clone());
    let comb = step_fact_atom(
        &format!("cmb{k}"),
        &pat,
        &[redex_atom(&inner, &norm_term, &prov_norm(&ps))],
        registry,
    )?;

    Ok(vec![norm, comb])
}

/// Build and encode a `((step <id>) (, <patterns>) (, <templates>))` step fact
/// as a single `Atom`, so variables are numbered 0-based in first-occurrence
/// order across the whole record (patterns before templates) -- the global scope
/// the kernel reads after the driver promotes it to an `(exec ..)`.
fn step_fact_atom(
    id: &str,
    patterns: &[Atom],
    templates: &[Atom],
    registry: &mut GroundedRegistry,
) -> crate::error::Result<Vec<u8>> {
    let step_id = Atom::expr([Atom::sym("step"), Atom::sym(id)]);
    let fact = Atom::expr([step_id, comma_atom(patterns), comma_atom(templates)]);
    let mut bytes = Vec::new();
    let mut vars = Vec::new();
    codec::encode_zero_based_into(&fact, &mut bytes, &mut vars, registry)?;
    Ok(bytes)
}

// --- atom builders ----------------------------------------------------------

fn fresh(name: &str) -> Atom {
    Atom::Variable(VariableAtom::new(name).make_unique())
}

fn comma_atom(factors: &[Atom]) -> Atom {
    let mut children = Vec::with_capacity(factors.len() + 1);
    children.push(Atom::sym(","));
    children.extend(factors.iter().cloned());
    Atom::expr(children)
}

fn goal_atom(term: &Atom) -> Atom {
    Atom::expr([Atom::sym("goal"), term.clone()])
}

fn wnorm_atom(term: &Atom) -> Atom {
    Atom::expr([Atom::sym("wnorm"), term.clone()])
}

fn redex_atom(goal: &Atom, term: &Atom, prov: &Atom) -> Atom {
    Atom::expr([Atom::sym("redex"), goal.clone(), term.clone(), prov.clone()])
}

fn awaiting_atom(goal: &Atom, rhs: &Atom, prov: &Atom, rid: &Atom) -> Atom {
    Atom::expr([Atom::sym("awaiting"), goal.clone(), rhs.clone(), prov.clone(), rid.clone()])
}

fn result_atom(subject: &Atom, prov: &Atom, answer: &Atom) -> Atom {
    Atom::expr([Atom::sym("result"), subject.clone(), prov.clone(), answer.clone()])
}

/// Normalize provenance `(pn p1 .. pk)` embedding child provenances.
fn prov_norm(child_provs: &[Atom]) -> Atom {
    let mut children = Vec::with_capacity(child_provs.len() + 1);
    children.push(Atom::sym("pn"));
    children.extend(child_provs.iter().cloned());
    Atom::expr(children)
}

/// Apply provenance `(pc rN $p $q)`: rule id + redex prov + reduct prov.
fn prov_apply(rid: &str, p: &Atom, q: &Atom) -> Atom {
    Atom::expr([Atom::sym("pc"), Atom::sym(rid), p.clone(), q.clone()])
}

/// If `atom` is `(op a1..an)` with `op` an executable grounded atom, return
/// `(op, args)` -- the host-call site.
fn grounded_app(atom: &Atom) -> Option<(&Atom, &[Atom])> {
    if let Atom::Expression(e) = atom {
        let cs = e.children();
        if let Some(head) = cs.first() {
            if let Atom::Grounded(g) = head {
                if g.as_grounded().as_execute().is_some() {
                    return Some((head, &cs[1..]));
                }
            }
        }
    }
    None
}

/// Encode each host result value `w` as `(result G (ph P i) w)` into `out`.
/// A host result that is a reducible expression is out of scope (deopt); pure
/// ops and `add-atom`/`remove-atom` return grounded/symbol values.
fn encode_host_results(
    ws: &[Atom],
    g_bytes: &[u8],
    p_bytes: &[u8],
    registry: &mut GroundedRegistry,
    out: &mut Vec<Vec<u8>>,
) -> Result<(), DeoptReason> {
    let result_sym = symbol("result");
    let ph = symbol("ph");
    for (i, w) in ws.iter().enumerate() {
        // Leaves (symbols/grounded values) and unit `()` are values; a non-empty
        // expression result would need further evaluation -> out of scope (deopt).
        if let Atom::Expression(e) = w {
            if !e.children().is_empty() {
                return Err(DeoptReason::Unsupported("host result is a compound expression".into()));
            }
        }
        let mut w_bytes = Vec::new();
        let mut vars = Vec::new();
        if codec::encode_zero_based_into(w, &mut w_bytes, &mut vars, registry).is_err() {
            return Err(DeoptReason::Oversize);
        }
        // (ph P i): distinct per redex (P) and result index (i) -> multiplicity.
        let idx = symbol(&i.to_string());
        let prov = expr(&[&ph, p_bytes, &idx]);
        out.push(expr(&[&result_sym, g_bytes, &prov, &w_bytes]));
    }
    Ok(())
}

// --- byte helpers -----------------------------------------------------------

fn goal_prefix() -> Vec<u8> {
    let mut prefix = vec![item_byte(Tag::Arity(2))];
    prefix.extend_from_slice(&symbol("goal"));
    prefix
}

fn redex_prefix() -> Vec<u8> {
    let mut prefix = vec![item_byte(Tag::Arity(4))];
    prefix.extend_from_slice(&symbol("redex"));
    prefix
}

fn result_prefix() -> Vec<u8> {
    let mut prefix = vec![item_byte(Tag::Arity(4))];
    prefix.extend_from_slice(&symbol("result"));
    prefix
}

fn exec_prefix() -> Vec<u8> {
    let mut prefix = vec![item_byte(Tag::Arity(4))];
    prefix.extend_from_slice(&symbol("exec"));
    prefix
}

/// Count stored paths that are *not* `(exec ..)` records. Derived facts only
/// accumulate, so a stable count across a pump round is a fixpoint.
fn fact_count(kernel: &KernelSpace) -> usize {
    let prefix = exec_prefix();
    kernel.paths().iter().filter(|p| !p.starts_with(&prefix)).count()
}

/// Byte length of the first encoded atom in `bytes[pos..]` (handles symbols,
/// grounded sentinels, variables, and nested expressions).
fn span_len(bytes: &[u8], pos: usize) -> Option<usize> {
    match byte_item(*bytes.get(pos)?) {
        Tag::Arity(n) => {
            let mut total = 1usize;
            for _ in 0..n {
                total += span_len(bytes, pos + total)?;
            }
            Some(total)
        }
        Tag::SymbolSize(s) => Some(1 + s as usize),
        Tag::NewVar => Some(1),
        Tag::VarRef(_) => Some(1),
    }
}

/// Max child-count over all `Expression` nodes in `atom` (0 if none).
fn max_expr_arity(atom: &Atom) -> usize {
    match atom {
        Atom::Expression(e) => e
            .children()
            .iter()
            .map(max_expr_arity)
            .fold(e.children().len(), usize::max),
        _ => 0,
    }
}

/// The leading symbol of an expression (`(head ...)`), if any.
fn expr_head(atom: &Atom) -> Option<&str> {
    if let Atom::Expression(e) = atom {
        if let Some(Atom::Symbol(s)) = e.children().first() {
            return Some(s.name());
        }
    }
    None
}

/// Whether `atom` contains, anywhere, an application of one of `heads`.
fn calls_defined_head(atom: &Atom, heads: &HashSet<&str>) -> bool {
    if let Atom::Expression(e) = atom {
        if let Some(h) = expr_head(atom) {
            if heads.contains(h) {
                return true;
            }
        }
        return e.children().iter().any(|c| calls_defined_head(c, heads));
    }
    false
}

/// Whether the program is structurally recursive: some rule's RHS calls a head
/// that is itself defined by an equation (self- or mutual recursion / descent).
fn program_is_recursive(equations: &[(Atom, Atom)]) -> bool {
    let heads: HashSet<&str> = equations.iter().filter_map(|(l, _)| expr_head(l)).collect();
    if heads.is_empty() {
        return false;
    }
    equations
        .iter()
        .any(|(_, rhs)| calls_defined_head(rhs, &heads))
}

/// The self-perpetuating driver:
/// `(exec drive (, ((step $r) $pat $tpl) (exec drive $dp $dt))
///              (, (exec $r $pat $tpl)   (exec drive $dp $dt)))`.
fn build_driver() -> Vec<u8> {
    let step_r = expr(&[&symbol("step"), &new_var()]); // (step $r)
    let f1 = expr(&[&step_r, &new_var(), &new_var()]); // ((step $r) $pat $tpl)
    let f2 = expr(&[&symbol("exec"), &symbol("drive"), &new_var(), &new_var()]); // (exec drive $dp $dt)
    let t1 = expr(&[&symbol("exec"), &var_ref(0), &var_ref(1), &var_ref(2)]); // (exec $r $pat $tpl)
    let t2 = expr(&[&symbol("exec"), &symbol("drive"), &var_ref(3), &var_ref(4)]); // (exec drive $dp $dt)
    exec(&symbol("drive"), &[&f1, &f2], &[&t1, &t2])
}

#[cfg(test)]
mod tests {
    use super::*;

    fn rule(lhs: Atom, rhs: Atom) -> (Atom, Atom) {
        (lhs, rhs)
    }

    use crate::reducer::{DeoptHost, HostCall, HostOutcome, SpaceOp};

    fn reduce_to_strings(program: &MorkProgram, expr: &Atom) -> Vec<String> {
        reduce_with(program, expr, &DeoptHost)
    }

    fn reduce_with(program: &MorkProgram, expr: &Atom, host: &dyn HostCall) -> Vec<String> {
        match program.reduce(
            expr,
            &Budget { max_steps: 200_000, max_results: usize::MAX, deadline: None },
            host,
        ) {
            ReduceOutcome::Reduced { results, .. } => {
                let mut v: Vec<String> = results.iter().map(|a| a.to_string()).collect();
                v.sort();
                v
            }
            ReduceOutcome::Deopt(r) => panic!("unexpected deopt: {r:?}"),
        }
    }

    fn s(n: usize) -> Atom {
        let mut a = Atom::sym("Z");
        for _ in 0..n {
            a = Atom::expr([Atom::sym("S"), a]);
        }
        a
    }

    #[test]
    fn identity() {
        let p = MorkProgram::compile(&[rule(
            Atom::expr([Atom::sym("id"), Atom::var("x")]),
            Atom::var("x"),
        )]);
        assert!(p.supported);
        assert_eq!(reduce_to_strings(&p, &Atom::expr([Atom::sym("id"), Atom::sym("A")])), vec!["A"]);
    }

    #[test]
    fn chain() {
        let p = MorkProgram::compile(&[
            rule(Atom::expr([Atom::sym("f"), Atom::var("x")]), Atom::expr([Atom::sym("g"), Atom::var("x")])),
            rule(Atom::expr([Atom::sym("g"), Atom::var("x")]), Atom::var("x")),
        ]);
        assert_eq!(reduce_to_strings(&p, &Atom::expr([Atom::sym("f"), Atom::sym("A")])), vec!["A"]);
    }

    #[test]
    fn nondeterminism() {
        let p = MorkProgram::compile(&[
            rule(Atom::expr([Atom::sym("choose")]), Atom::sym("A")),
            rule(Atom::expr([Atom::sym("choose")]), Atom::sym("B")),
        ]);
        assert_eq!(reduce_to_strings(&p, &Atom::expr([Atom::sym("choose")])), vec!["A", "B"]);
    }

    #[test]
    fn no_match_returns_self() {
        let p = MorkProgram::compile(&[rule(
            Atom::expr([Atom::sym("h"), Atom::sym("A")]),
            Atom::sym("B"),
        )]);
        assert_eq!(reduce_to_strings(&p, &Atom::expr([Atom::sym("h"), Atom::sym("C")])), vec!["(h C)"]);
    }

    #[test]
    fn diamond_preserves_multiplicity() {
        let p = MorkProgram::compile(&[
            rule(Atom::expr([Atom::sym("f")]), Atom::expr([Atom::sym("g")])),
            rule(Atom::expr([Atom::sym("f")]), Atom::expr([Atom::sym("h")])),
            rule(Atom::expr([Atom::sym("g")]), Atom::sym("A")),
            rule(Atom::expr([Atom::sym("h")]), Atom::sym("A")),
        ]);
        assert_eq!(reduce_to_strings(&p, &Atom::expr([Atom::sym("f")])), vec!["A", "A"]);
    }

    #[test]
    fn duplicate_rule_preserves_multiplicity() {
        let p = MorkProgram::compile(&[
            rule(Atom::expr([Atom::sym("f")]), Atom::sym("A")),
            rule(Atom::expr([Atom::sym("f")]), Atom::sym("A")),
        ]);
        assert_eq!(reduce_to_strings(&p, &Atom::expr([Atom::sym("f")])), vec!["A", "A"]);
    }

    fn count_program() -> MorkProgram {
        MorkProgram::compile(&[
            rule(Atom::expr([Atom::sym("count"), Atom::sym("Z")]), Atom::sym("Z")),
            rule(
                Atom::expr([Atom::sym("count"), Atom::expr([Atom::sym("S"), Atom::var("n")])]),
                Atom::expr([Atom::sym("S"), Atom::expr([Atom::sym("count"), Atom::var("n")])]),
            ),
        ])
    }

    #[test]
    fn recursion_reduces() {
        let p = count_program();
        assert!(p.supported);
        assert_eq!(reduce_to_strings(&p, &Atom::expr([Atom::sym("count"), s(0)])), vec!["Z"]);
        assert_eq!(reduce_to_strings(&p, &Atom::expr([Atom::sym("count"), s(3)])), vec![s(3).to_string()]);
    }

    #[test]
    fn append_reduces() {
        let p = MorkProgram::compile(&[
            rule(Atom::expr([Atom::sym("append"), Atom::sym("Nil"), Atom::var("ys")]), Atom::var("ys")),
            rule(
                Atom::expr([
                    Atom::sym("append"),
                    Atom::expr([Atom::sym("Cons"), Atom::var("x"), Atom::var("xs")]),
                    Atom::var("ys"),
                ]),
                Atom::expr([
                    Atom::sym("Cons"),
                    Atom::var("x"),
                    Atom::expr([Atom::sym("append"), Atom::var("xs"), Atom::var("ys")]),
                ]),
            ),
        ]);
        let input = Atom::expr([
            Atom::sym("append"),
            Atom::expr([Atom::sym("Cons"), Atom::sym("a"), Atom::sym("Nil")]),
            Atom::expr([Atom::sym("Cons"), Atom::sym("b"), Atom::sym("Nil")]),
        ]);
        assert_eq!(reduce_to_strings(&p, &input), vec!["(Cons a (Cons b Nil))"]);
    }

    #[test]
    fn nondeterministic_descent_multiplicity() {
        let p = MorkProgram::compile(&[
            rule(Atom::expr([Atom::sym("gen"), Atom::sym("Z")]), Atom::sym("A")),
            rule(Atom::expr([Atom::sym("gen"), Atom::sym("Z")]), Atom::sym("B")),
            rule(
                Atom::expr([Atom::sym("gen"), Atom::expr([Atom::sym("S"), Atom::var("n")])]),
                Atom::expr([Atom::sym("C"), Atom::expr([Atom::sym("gen"), Atom::var("n")])]),
            ),
        ]);
        assert_eq!(reduce_to_strings(&p, &Atom::expr([Atom::sym("gen"), s(0)])), vec!["A", "B"]);
        assert_eq!(reduce_to_strings(&p, &Atom::expr([Atom::sym("gen"), s(1)])), vec!["(C A)", "(C B)"]);
    }

    #[test]
    fn multi_call_descent() {
        let p = MorkProgram::compile(&[
            rule(
                Atom::expr([Atom::sym("double"), Atom::var("x")]),
                Atom::expr([Atom::sym("S"), Atom::expr([Atom::sym("S"), Atom::var("x")])]),
            ),
            rule(Atom::expr([Atom::sym("mapdouble"), Atom::sym("Nil")]), Atom::sym("Nil")),
            rule(
                Atom::expr([Atom::sym("mapdouble"), Atom::expr([Atom::sym("Cons"), Atom::var("x"), Atom::var("xs")])]),
                Atom::expr([
                    Atom::sym("Cons"),
                    Atom::expr([Atom::sym("double"), Atom::var("x")]),
                    Atom::expr([Atom::sym("mapdouble"), Atom::var("xs")]),
                ]),
            ),
        ]);
        let input = Atom::expr([
            Atom::sym("mapdouble"),
            Atom::expr([Atom::sym("Cons"), s(0), Atom::expr([Atom::sym("Cons"), s(1), Atom::sym("Nil")])]),
        ]);
        assert_eq!(reduce_to_strings(&p, &input), vec!["(Cons (S (S Z)) (Cons (S (S (S Z))) Nil))"]);
    }

    #[test]
    fn cartesian_multiplicity() {
        let p = MorkProgram::compile(&[
            rule(Atom::expr([Atom::sym("g")]), Atom::sym("A")),
            rule(Atom::expr([Atom::sym("g")]), Atom::sym("B")),
            rule(
                Atom::expr([Atom::sym("mk")]),
                Atom::expr([Atom::sym("P"), Atom::expr([Atom::sym("g")]), Atom::expr([Atom::sym("g")])]),
            ),
        ]);
        assert_eq!(
            reduce_to_strings(&p, &Atom::expr([Atom::sym("mk")])),
            vec!["(P A A)", "(P A B)", "(P B A)", "(P B B)"]
        );
    }

    #[test]
    fn compose_call_by_value() {
        // (f (g Z)): the argument (g Z) is evaluated before f applies.
        let p = MorkProgram::compile(&[
            rule(Atom::expr([Atom::sym("g"), Atom::var("x")]), Atom::expr([Atom::sym("S"), Atom::var("x")])),
            rule(
                Atom::expr([Atom::sym("f"), Atom::expr([Atom::sym("S"), Atom::var("y")])]),
                Atom::expr([Atom::sym("got"), Atom::var("y")]),
            ),
        ]);
        let input = Atom::expr([Atom::sym("f"), Atom::expr([Atom::sym("g"), Atom::sym("Z")])]);
        assert_eq!(reduce_to_strings(&p, &input), vec!["(got Z)"]);
    }

    #[test]
    fn compose_nondet_fans_out() {
        let p = MorkProgram::compile(&[
            rule(Atom::expr([Atom::sym("g")]), Atom::sym("A")),
            rule(Atom::expr([Atom::sym("g")]), Atom::sym("B")),
            rule(Atom::expr([Atom::sym("h"), Atom::var("x")]), Atom::expr([Atom::sym("w"), Atom::var("x")])),
        ]);
        let input = Atom::expr([Atom::sym("h"), Atom::expr([Atom::sym("g")])]);
        assert_eq!(reduce_to_strings(&p, &input), vec!["(w A)", "(w B)"]);
    }

    #[test]
    fn eval_under_constructor() {
        let p = MorkProgram::compile(&[rule(Atom::expr([Atom::sym("g")]), Atom::sym("A"))]);
        let input = Atom::expr([Atom::sym("Cons"), Atom::expr([Atom::sym("g")]), Atom::sym("Nil")]);
        assert_eq!(reduce_to_strings(&p, &input), vec!["(Cons A Nil)"]);
    }

    #[test]
    fn compose_nomatch_keeps_normalized() {
        // (g) -> X, then (f X) matches no rule -> NotReducible -> (f X).
        let p = MorkProgram::compile(&[
            rule(Atom::expr([Atom::sym("g")]), Atom::sym("X")),
            rule(Atom::expr([Atom::sym("f"), Atom::expr([Atom::sym("S"), Atom::var("y")])]), Atom::sym("ok")),
        ]);
        let input = Atom::expr([Atom::sym("f"), Atom::expr([Atom::sym("g")])]);
        assert_eq!(reduce_to_strings(&p, &input), vec!["(f X)"]);
    }

    #[test]
    fn nested_call_argument_reduces() {
        // (count (count Z)): inner (count Z) -> Z, then (count Z) -> Z.
        let p = count_program();
        let input = Atom::expr([Atom::sym("count"), Atom::expr([Atom::sym("count"), Atom::sym("Z")])]);
        assert_eq!(reduce_to_strings(&p, &input), vec!["Z"]);
    }

    fn host_op(name: &str, f: fn(&[Atom]) -> Result<Vec<Atom>, hyperon_atom::ExecError>) -> Atom {
        Atom::gnd(hyperon_atom::gnd::GroundedFunctionAtom::new(
            name.to_string().into(),
            Atom::sym("Op"),
            f,
        ))
    }

    /// Executes any grounded op (a pure test policy).
    struct PureHost;
    impl HostCall for PureHost {
        fn call(&self, op: &Atom, args: &[Atom]) -> HostOutcome {
            if let Atom::Grounded(g) = op {
                if let Some(ex) = g.as_grounded().as_execute() {
                    return match ex.execute(args) {
                        Ok(rs) => HostOutcome::Pure(rs),
                        Err(_) => HostOutcome::NoReduce,
                    };
                }
            }
            HostOutcome::Deopt
        }
    }

    #[test]
    fn host_pure_executes() {
        // (= (call) (myop)); !(call) -> the host executes (myop) -> HostResult.
        let myop = host_op("myop", |_| Ok(vec![Atom::sym("HostResult")]));
        let p = MorkProgram::compile(&[rule(Atom::expr([Atom::sym("call")]), Atom::expr([myop.clone()]))]);
        assert!(p.supported, "grounded ops in rules now compile");
        assert_eq!(
            reduce_with(&p, &Atom::expr([Atom::sym("call")]), &PureHost),
            vec!["HostResult"]
        );
    }

    /// Defers any grounded op as a single `Add` effect returning unit.
    struct EffectHost;
    impl HostCall for EffectHost {
        fn call(&self, _op: &Atom, args: &[Atom]) -> HostOutcome {
            HostOutcome::Effect {
                delta: vec![SpaceOp::Add(args[0].clone())],
                result: vec![Atom::sym("unit")],
            }
        }
    }

    #[test]
    fn host_effect_records_delta() {
        // !(assert Fact): the host defers (Add Fact) and returns unit.
        let assert_op = host_op("assert", |_| Ok(vec![Atom::sym("unit")]));
        let p = MorkProgram::compile(&[]);
        let input = Atom::expr([assert_op, Atom::sym("Fact")]);
        match p.reduce(
            &input,
            &Budget { max_steps: 100_000, max_results: usize::MAX, deadline: None },
            &EffectHost,
        ) {
            ReduceOutcome::Reduced { results, delta } => {
                assert_eq!(results.iter().map(|a| a.to_string()).collect::<Vec<_>>(), vec!["unit"]);
                assert_eq!(delta, vec![SpaceOp::Add(Atom::sym("Fact"))]);
            }
            ReduceOutcome::Deopt(r) => panic!("unexpected deopt: {r:?}"),
        }
    }

    #[test]
    fn grounded_deopts_under_default_host() {
        // With the default DeoptHost, a grounded op deopts.
        let myop = host_op("myop", |_| Ok(vec![Atom::sym("R")]));
        let p = MorkProgram::compile(&[]);
        let input = Atom::expr([myop]);
        assert!(matches!(
            p.reduce(&input, &Budget::unbounded(), &DeoptHost),
            ReduceOutcome::Deopt(_)
        ));
    }

    #[test]
    fn classifies_recursive_vs_flat() {
        // `count` descends under `S` -> recursive; `id` does not -> flat.
        let recursive = MorkProgram::compile(&[
            rule(Atom::expr([Atom::sym("count"), Atom::sym("Z")]), Atom::sym("Z")),
            rule(
                Atom::expr([Atom::sym("count"), Atom::expr([Atom::sym("S"), Atom::var("n")])]),
                Atom::expr([Atom::sym("S"), Atom::expr([Atom::sym("count"), Atom::var("n")])]),
            ),
        ]);
        assert!(recursive.has_recursive_rules());

        let flat = MorkProgram::compile(&[rule(
            Atom::expr([Atom::sym("id"), Atom::var("x")]),
            Atom::var("x"),
        )]);
        assert!(!flat.has_recursive_rules());
    }

    #[test]
    fn deadline_backstop_deopts() {
        // A deadline already in the past forces a deopt on the first pump round,
        // and bumps the deadline-deopt counter (the T0 backstop).
        let p = MorkProgram::compile(&[rule(
            Atom::expr([Atom::sym("count"), Atom::expr([Atom::sym("S"), Atom::var("n")])]),
            Atom::expr([Atom::sym("S"), Atom::expr([Atom::sym("count"), Atom::var("n")])]),
        )]);
        crate::counters::reset();
        let budget = Budget {
            max_steps: 1_000_000,
            max_results: usize::MAX,
            deadline: Some(std::time::Instant::now()),
        };
        let outcome = p.reduce(&Atom::expr([Atom::sym("count"), s(6)]), &budget, &DeoptHost);
        assert!(matches!(outcome, ReduceOutcome::Deopt(_)));
        assert_eq!(crate::counters::snapshot().deadline_deopts, 1);
    }
}
