//! Compile pure `(= lhs rhs)` equations to self-driving MORK exec-records and
//! reduce in the kernel. Two compiled schemes, chosen per program:
//!
//! - **Top-level rewriting** (Phase 10.2b/10.3a, [`Strategy::TopLevel`]).
//!   Reduction state is provenance-tagged `(eval <prov> <term>)` facts in a
//!   scratch [`KernelSpace`]. Each equation becomes a persistent step fact
//!   `((step rN) (, (eval $prov <lhs>)) (, (eval (rN $prov) <rhs>)))`; a
//!   self-perpetuating driver exec promotes each step to a live `(exec rN <pat>
//!   <tpl>)` (the kernel's `bc0` idiom) and re-emits itself, so the kernel
//!   rewrites `(eval p E)` -> `(eval (rN p) E')` to a fixpoint. The provenance
//!   `$prov` (extended by each rule's id) makes identical results of distinct
//!   derivations distinct paths, so the set-like `PathMap` preserves MeTTa's
//!   result *multiplicity* (Phase 10.3a). Sound only when every rewrite stays at
//!   the top level (no function call appears strictly below a constructor).
//!
//! - **Relational descent** (Phase 10.2c, [`Strategy::Relational`]). For
//!   structural recursion that *does* descend under a constructor (`count`,
//!   `length`, `append`), top-level rewriting cannot express the recursive call
//!   under the constructor. Instead we backward-chain over three derived
//!   predicates `goal`/`result`/`waiting`: a base rule turns a `(goal lhs)` into
//!   a `(result lhs rhs)`; a recursive rule splits a `(goal lhs)` into a sub
//!   `(goal call)` plus a `(waiting lhs)` continuation, and a 2-factor join
//!   `(, (waiting lhs) (result call $res))` recombines the sub-result into the
//!   parent `(result lhs rhs[call:=$res])`. The same driver promotes every step.
//!
//! In both schemes the Rust side pumps `metta_calculus` in chunks until the
//! derived (non-`exec`) fact set is stable (or a budget), then extracts results.
//! Anything outside these subsets (grounded execution, >1 recursive call per
//! rule, nested function-call arguments) deopts. Only built with the `reducer`
//! feature.

use std::collections::HashSet;

use hyperon_atom::matcher::match_atoms;
use hyperon_atom::{Atom, VariableAtom};
use mork_expr::{item_byte, Tag};

use crate::codec;
use crate::grounded::GroundedRegistry;
use crate::kernel_adapter::{exec, expr, new_var, symbol, var_ref, KernelSpace};
use crate::reducer::{Budget, DeoptReason};

/// `(eval <prov> <term>)` path prefix: `Arity(3)` then the `eval` symbol. The
/// provenance argument (a per-derivation tag) makes otherwise-identical results
/// of distinct derivations distinct paths, so the set-like `PathMap` preserves
/// MeTTa's result multiplicity (Phase 10.3a).
fn eval_prefix() -> Vec<u8> {
    let mut prefix = vec![item_byte(Tag::Arity(3))];
    prefix.extend_from_slice(&symbol("eval"));
    prefix
}

/// Reserved base-provenance symbol seeded with the query (`(eval pnil E)`).
const PROV_NIL: &str = "pnil";

/// Outcome of attempting a compiled reduction.
#[derive(Debug)]
pub enum ReduceOutcome {
    /// Reduced in the kernel to this result multiset.
    Reduced(Vec<Atom>),
    /// Not handled by the compiled path; the caller must use the reference.
    Deopt(DeoptReason),
}

/// Which compiled reduction scheme a program uses.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Strategy {
    /// `(eval E)` top-level rewriting (Phase 10.2b).
    TopLevel,
    /// `goal`/`result`/`waiting` backward-chaining (Phase 10.2c): handles
    /// structural recursion that descends under constructors.
    Relational,
    /// Not handled by any compiled scheme; `reduce` deopts.
    Unsupported,
}

/// A relational rule classified by its RHS calls.
enum RuleKind {
    /// RHS has no function-headed subterm: `(goal lhs) -> (result lhs prov rhs)`.
    Base,
    /// RHS has `k >= 1` maximal function-headed subterms (the calls to evaluate),
    /// each with call-free arguments.
    Recursive { calls: Vec<Atom> },
}

/// A compiled pure-equality program (top-level or relational subset).
pub struct MorkProgram {
    /// `(lhs, rhs)` of each equation, kept for the reducibility test.
    rules: Vec<(Atom, Atom)>,
    /// Head symbols that are functions (LHS heads).
    functions: HashSet<String>,
    /// The compiled scheme; [`Strategy::Unsupported`] makes `reduce` deopt.
    strategy: Strategy,
    /// Grounded values interned while encoding rules (cloned per `reduce`).
    registry: GroundedRegistry,
    /// Encoded step facts (`(eval ...)` rules, or `goal`/`result`/`waiting`
    /// rules, depending on `strategy`).
    step_facts: Vec<Vec<u8>>,
    /// Encoded self-perpetuating driver exec.
    driver: Vec<u8>,
}

impl MorkProgram {
    /// Compile equations `(lhs, rhs)`. Always succeeds; an unsupported program
    /// is recorded so `reduce` deopts.
    pub fn compile(equations: &[(Atom, Atom)]) -> Self {
        let functions: HashSet<String> =
            equations.iter().filter_map(|(lhs, _)| head_symbol(lhs)).collect();

        let pure = equations
            .iter()
            .all(|(lhs, rhs)| !has_executable_grounded(lhs) && !has_executable_grounded(rhs));

        // Prefer the proven top-level scheme when no rule descends under a
        // constructor; otherwise try the relational descent scheme.
        let top_level_safe =
            pure && equations.iter().all(|(_, rhs)| !has_function_below_root(rhs, &functions));

        let mut registry = GroundedRegistry::new();
        let mut step_facts = Vec::new();

        if top_level_safe {
            for (i, (lhs, rhs)) in equations.iter().enumerate() {
                match compile_rule(i, lhs, rhs, &mut registry) {
                    Ok(fact) => step_facts.push(fact),
                    // An un-encodable rule (oversize, etc.) makes the whole
                    // program deopt rather than reduce with a missing rule.
                    Err(_) => return Self::with_strategy(equations, functions, Strategy::Unsupported),
                }
            }
            return Self::built(equations, functions, Strategy::TopLevel, registry, step_facts);
        }

        // Relational: every rule must be base or a multi-call rule (calls with
        // value arguments), with a well-formed `(f ...)` LHS and no grounded
        // execution. Nondeterminism/multiplicity is handled by per-derivation
        // provenance (10.3b), so no determinism guard is needed.
        let relational_ok = pure
            && equations
                .iter()
                .all(|(lhs, rhs)| head_symbol(lhs).is_some() && classify_rule(rhs, &functions).is_some());

        if relational_ok {
            for (i, (lhs, rhs)) in equations.iter().enumerate() {
                let kind = classify_rule(rhs, &functions).expect("relational_ok checked");
                match compile_relational_rule(i, lhs, rhs, &kind, &functions, &mut registry) {
                    Ok(mut facts) => step_facts.append(&mut facts),
                    Err(_) => return Self::with_strategy(equations, functions, Strategy::Unsupported),
                }
            }
            return Self::built(equations, functions, Strategy::Relational, registry, step_facts);
        }

        Self::with_strategy(equations, functions, Strategy::Unsupported)
    }

    fn built(
        equations: &[(Atom, Atom)],
        functions: HashSet<String>,
        strategy: Strategy,
        registry: GroundedRegistry,
        step_facts: Vec<Vec<u8>>,
    ) -> Self {
        Self {
            rules: equations.to_vec(),
            functions,
            strategy,
            registry,
            step_facts,
            driver: build_driver(),
        }
    }

    fn with_strategy(
        equations: &[(Atom, Atom)],
        functions: HashSet<String>,
        strategy: Strategy,
    ) -> Self {
        Self {
            rules: equations.to_vec(),
            functions,
            strategy,
            registry: GroundedRegistry::new(),
            step_facts: Vec::new(),
            driver: Vec::new(),
        }
    }

    /// Reduce `expr_atom` in the kernel, or deopt. `budget.max_steps` caps the
    /// total `metta_calculus` steps before giving up (deopt).
    pub fn reduce(&self, expr_atom: &Atom, budget: &Budget) -> ReduceOutcome {
        if self.strategy == Strategy::Unsupported {
            return ReduceOutcome::Deopt(DeoptReason::NotCompiledYet);
        }
        if has_executable_grounded(expr_atom) {
            return ReduceOutcome::Deopt(DeoptReason::GroundedExecution);
        }
        // The input itself must be `(f <values>)`: a function below the root is a
        // nested call whose argument would need evaluation first (out of scope
        // for both schemes).
        if has_function_below_root(expr_atom, &self.functions) {
            return ReduceOutcome::Deopt(DeoptReason::Unsupported(
                "reduction would descend under a constructor".into(),
            ));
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

        // Seed the kernel: rules (step facts) + driver + the reduction task.
        // TopLevel seeds `(eval pnil E)` (base provenance); Relational `(goal E)`.
        let task = match self.strategy {
            Strategy::TopLevel => expr(&[&symbol("eval"), &symbol(PROV_NIL), &seed_bytes]),
            Strategy::Relational => expr(&[&symbol("goal"), &seed_bytes]),
            Strategy::Unsupported => unreachable!(),
        };
        let mut kernel = KernelSpace::new();
        for fact in &self.step_facts {
            kernel.insert_encoded(fact);
        }
        kernel.insert_encoded(&self.driver);
        kernel.insert_encoded(&task);

        // Pump metta_calculus in chunks until the derived (non-exec) fact set
        // stops growing. Those facts only accumulate (PathMap is a set; exec
        // records churn but are excluded), so a stable count is a fixpoint.
        let chunk = (self.step_facts.len() as u64 * 4 + 64).max(64);
        match self.strategy {
            Strategy::TopLevel => {
                if let Some(d) = self.pump(&mut kernel, chunk, budget, false, &registry) {
                    return d;
                }
                self.extract_top_level(&kernel, &registry)
            }
            Strategy::Relational => {
                if let Some(d) = self.pump(&mut kernel, chunk, budget, true, &registry) {
                    return d;
                }
                self.extract_relational(&kernel, expr_atom, &registry)
            }
            Strategy::Unsupported => unreachable!(),
        }
    }

    /// Pump the kernel to a fixpoint over the non-`exec` fact set. When
    /// `inject_self` (the relational scheme), before each round inject a
    /// self-result for every spawned `(goal S)` that is NotReducible (matches no
    /// rule LHS and has no result yet), so a stuck subgoal does not starve the
    /// combine join. Returns `Some(Deopt)` on budget overrun, else `None`.
    fn pump(
        &self,
        kernel: &mut KernelSpace,
        chunk: u64,
        budget: &Budget,
        inject_self: bool,
        registry: &GroundedRegistry,
    ) -> Option<ReduceOutcome> {
        let mut total = 0u64;
        loop {
            let before = fact_count(kernel);
            if inject_self {
                self.inject_notreducible_self(kernel, registry);
            }
            kernel.run(&Budget {
                max_steps: chunk,
                max_results: usize::MAX,
                deadline: None,
            });
            total += chunk;
            let after = fact_count(kernel);
            if after == before {
                return None;
            }
            if total > budget.max_steps {
                return Some(ReduceOutcome::Deopt(DeoptReason::Unsupported(
                    "reduction budget exceeded".into(),
                )));
            }
        }
    }

    /// Inject `(result S pself S)` for every `(goal S)` that has no result and
    /// whose `S` matches no rule LHS (a NotReducible subgoal -> itself).
    fn inject_notreducible_self(&self, kernel: &mut KernelSpace, registry: &GroundedRegistry) {
        let goal_pfx = goal_prefix();
        let result_pfx = result_prefix();
        let paths = kernel.paths();
        let mut to_insert: Vec<Vec<u8>> = Vec::new();
        for path in &paths {
            if !path.starts_with(&goal_pfx) {
                continue;
            }
            let s_bytes = &path[goal_pfx.len()..];
            // Already has a result for this subject?
            let mut subj_result_pfx = result_pfx.clone();
            subj_result_pfx.extend_from_slice(s_bytes);
            if paths.iter().any(|p| p.starts_with(&subj_result_pfx)) {
                continue;
            }
            // Reducible? (decode the subject and test against rule LHSs.)
            let Ok(subject) = codec::decode(s_bytes, registry) else {
                continue;
            };
            if self.reducible(&subject) {
                continue;
            }
            let result_sym = symbol("result");
            let pself_sym = symbol(PROV_SELF);
            to_insert.push(expr(&[&result_sym, s_bytes, &pself_sym, s_bytes]));
        }
        for fact in to_insert {
            kernel.insert_encoded(&fact);
        }
    }

    /// Top-level extraction: an `(eval E)` whose `E` matches no rule LHS.
    fn extract_top_level(&self, kernel: &KernelSpace, registry: &GroundedRegistry) -> ReduceOutcome {
        let prefix = eval_prefix();
        let mut results = Vec::new();
        for path in eval_paths(kernel, &prefix) {
            let Ok(atom) = codec::decode(&path, registry) else {
                return ReduceOutcome::Deopt(DeoptReason::Unsupported("decode failed".into()));
            };
            if let Some(inner) = as_eval(&atom) {
                if !self.reducible(&inner) {
                    results.push(inner);
                }
            }
        }
        ReduceOutcome::Reduced(results)
    }

    /// Relational extraction: every `(result <input> $ans)` fact yields `$ans`.
    /// A `(goal <input>)` with no result is not-reducible -> `input` itself
    /// (matches Hyperon's `NotReducible`).
    fn extract_relational(
        &self,
        kernel: &KernelSpace,
        input: &Atom,
        registry: &GroundedRegistry,
    ) -> ReduceOutcome {
        let prefix = result_prefix();
        let mut results = Vec::new();
        for path in kernel.paths() {
            if !path.starts_with(&prefix) {
                continue;
            }
            let Ok(atom) = codec::decode(&path, registry) else {
                return ReduceOutcome::Deopt(DeoptReason::Unsupported("decode failed".into()));
            };
            if let Some((subject, answer)) = as_result(&atom) {
                if &subject == input {
                    results.push(answer);
                }
            }
        }
        if results.is_empty() {
            results.push(input.clone());
        }
        ReduceOutcome::Reduced(results)
    }

    /// Whether `e` matches some rule LHS (is a redex).
    fn reducible(&self, e: &Atom) -> bool {
        self.rules
            .iter()
            .any(|(lhs, _)| match_atoms(lhs, e).next().is_some())
    }
}

/// Encode one equation as a provenance-tagged step fact
/// `((step rN) (, (eval $prov lhs)) (, (eval (rN $prov) rhs)))`.
///
/// The pattern binds the parent's provenance `$prov` and rewrites the term;
/// the template wraps the provenance with this rule's id, so every derivation
/// gets a distinct provenance and identical results of distinct derivations
/// stay distinct paths (multiplicity-preserving, Phase 10.3a).
fn compile_rule(
    index: usize,
    lhs: &Atom,
    rhs: &Atom,
    registry: &mut GroundedRegistry,
) -> crate::error::Result<Vec<u8>> {
    let prov = Atom::Variable(VariableAtom::new("__prov").make_unique());
    let rule_id = Atom::sym(&format!("r{index}"));
    let pattern = Atom::expr([Atom::sym("eval"), prov.clone(), lhs.clone()]);
    let template = Atom::expr([
        Atom::sym("eval"),
        Atom::expr([rule_id, prov]),
        rhs.clone(),
    ]);
    step_fact_atom(&format!("r{index}"), &[pattern], &[template], registry)
}

/// Classify a rule by its RHS for the relational scheme. `None` means the rule
/// is unsupported: it has a call whose *argument* is itself function-headed
/// (nested/call-by-value, out of scope -- the scheme evaluates only independent
/// calls whose arguments are values).
fn classify_rule(rhs: &Atom, functions: &HashSet<String>) -> Option<RuleKind> {
    let mut calls = Vec::new();
    collect_maximal_calls(rhs, functions, &mut calls);
    if calls.is_empty() {
        return Some(RuleKind::Base);
    }
    // Every call's arguments must be call-free (the head is `children[0]`).
    for call in &calls {
        if let Atom::Expression(e) = call {
            if e
                .children()
                .iter()
                .skip(1)
                .any(|arg| contains_function_headed(arg, functions))
            {
                return None;
            }
        }
    }
    Some(RuleKind::Recursive { calls })
}

/// Collect the *maximal* function-headed subterms of `atom` in pre-order: when a
/// function-headed node is found, record it and do not recurse into it (its
/// arguments are checked separately by [`classify_rule`]).
fn collect_maximal_calls(atom: &Atom, functions: &HashSet<String>, out: &mut Vec<Atom>) {
    if let Atom::Expression(e) = atom {
        if let Some(Atom::Symbol(s)) = e.children().first() {
            if functions.contains(s.name()) {
                out.push(atom.clone());
                return;
            }
        }
        for c in e.children() {
            collect_maximal_calls(c, functions, out);
        }
    }
}

/// Compile a relational rule into one (base) or two (recursive) step facts.
///
/// Recursive rules with `k` calls compile a `(k+1)`-factor combine join whose
/// parent provenance embeds the tuple of child provenances, so distinct
/// combinations of (nondeterministic) child results stay distinct paths
/// (cartesian multiplicity).
fn compile_relational_rule(
    index: usize,
    lhs: &Atom,
    rhs: &Atom,
    kind: &RuleKind,
    functions: &HashSet<String>,
    registry: &mut GroundedRegistry,
) -> crate::error::Result<Vec<Vec<u8>>> {
    match kind {
        RuleKind::Base => {
            // ((step rNb) (, (goal lhs)) (, (result lhs (pb rN) rhs)))
            let fact = step_fact_atom(
                &format!("r{index}b"),
                &[goal_atom(lhs)],
                &[result_atom(lhs, &prov_base(index), rhs)],
                registry,
            )?;
            Ok(vec![fact])
        }
        RuleKind::Recursive { calls } => {
            // Fresh result + provenance var per call; rebuilt = rhs with each
            // maximal call replaced positionally by its result var.
            let res_vars: Vec<Atom> = (0..calls.len())
                .map(|_| Atom::Variable(VariableAtom::new("__res").make_unique()))
                .collect();
            let prov_vars: Vec<Atom> = (0..calls.len())
                .map(|_| Atom::Variable(VariableAtom::new("__prov").make_unique()))
                .collect();
            let rebuilt = rebuild_rhs(rhs, functions, &res_vars);

            // spawn: ((step rNs) (, (goal lhs)) (, (goal c1) .. (goal ck) (waiting lhs)))
            let mut spawn_tpl: Vec<Atom> = calls.iter().map(goal_atom).collect();
            spawn_tpl.push(waiting_atom(lhs));
            let spawn =
                step_fact_atom(&format!("r{index}s"), &[goal_atom(lhs)], &spawn_tpl, registry)?;

            // combine: ((step rNc)
            //   (, (waiting lhs) (result c1 $p1 $r1) .. (result ck $pk $rk))
            //   (, (result lhs (pc rN $p1 .. $pk) rebuilt)))
            let mut combine_pat: Vec<Atom> = Vec::with_capacity(calls.len() + 1);
            combine_pat.push(waiting_atom(lhs));
            for i in 0..calls.len() {
                combine_pat.push(result_atom(&calls[i], &prov_vars[i], &res_vars[i]));
            }
            let parent_prov = prov_comb(index, &prov_vars);
            let combine = step_fact_atom(
                &format!("r{index}c"),
                &combine_pat,
                &[result_atom(lhs, &parent_prov, &rebuilt)],
                registry,
            )?;
            Ok(vec![spawn, combine])
        }
    }
}

/// Rebuild `rhs`, replacing each maximal function-headed call (in pre-order)
/// with the matching `res_vars` entry. Traverses identically to
/// [`collect_maximal_calls`], so positions line up (sound for duplicate calls
/// like `(g) (g)`, unlike structural replacement).
fn rebuild_rhs(rhs: &Atom, functions: &HashSet<String>, res_vars: &[Atom]) -> Atom {
    let mut idx = 0usize;
    rebuild_inner(rhs, functions, res_vars, &mut idx)
}

fn rebuild_inner(atom: &Atom, functions: &HashSet<String>, res_vars: &[Atom], idx: &mut usize) -> Atom {
    if let Atom::Expression(e) = atom {
        if let Some(Atom::Symbol(s)) = e.children().first() {
            if functions.contains(s.name()) {
                let v = res_vars[*idx].clone();
                *idx += 1;
                return v;
            }
        }
        let children: Vec<Atom> = e
            .children()
            .iter()
            .map(|c| rebuild_inner(c, functions, res_vars, idx))
            .collect();
        return Atom::expr(children);
    }
    atom.clone()
}

/// Build and encode a `((step <id>) (, <patterns>) (, <templates>))` step fact
/// as a single `Atom`, so variables are numbered 0-based in first-occurrence
/// order across the whole record (patterns before templates) -- exactly the
/// global scope the kernel reads after the driver promotes it to an `(exec ..)`.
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

/// `(, f1 f2 ..)` as an `Atom`.
fn comma_atom(factors: &[Atom]) -> Atom {
    let mut children = Vec::with_capacity(factors.len() + 1);
    children.push(Atom::sym(","));
    children.extend(factors.iter().cloned());
    Atom::expr(children)
}

fn goal_atom(term: &Atom) -> Atom {
    Atom::expr([Atom::sym("goal"), term.clone()])
}

fn waiting_atom(term: &Atom) -> Atom {
    Atom::expr([Atom::sym("waiting"), term.clone()])
}

/// `(result S P A)`: subject `S` evaluates to answer `A` via provenance `P`.
fn result_atom(subject: &Atom, prov: &Atom, answer: &Atom) -> Atom {
    Atom::expr([Atom::sym("result"), subject.clone(), prov.clone(), answer.clone()])
}

/// Reserved provenance symbol for a NotReducible subgoal (a self-result).
const PROV_SELF: &str = "pself";

/// Base-rule provenance leaf `(pb rN)` (distinct per rule).
fn prov_base(index: usize) -> Atom {
    Atom::expr([Atom::sym("pb"), Atom::sym(&format!("r{index}"))])
}

/// Combine provenance `(pc rN $p1 .. $pk)` embedding the child provenances, so
/// distinct combinations of child derivations are distinct parent paths.
fn prov_comb(index: usize, child_provs: &[Atom]) -> Atom {
    let mut children = Vec::with_capacity(child_provs.len() + 2);
    children.push(Atom::sym("pc"));
    children.push(Atom::sym(&format!("r{index}")));
    children.extend(child_provs.iter().cloned());
    Atom::expr(children)
}

/// `(result S P A)` path prefix: `Arity(4)` then the `result` symbol.
fn result_prefix() -> Vec<u8> {
    let mut prefix = vec![item_byte(Tag::Arity(4))];
    prefix.extend_from_slice(&symbol("result"));
    prefix
}

/// `(goal S)` path prefix: `Arity(2)` then the `goal` symbol.
fn goal_prefix() -> Vec<u8> {
    let mut prefix = vec![item_byte(Tag::Arity(2))];
    prefix.extend_from_slice(&symbol("goal"));
    prefix
}

/// If `atom` is `(result S P A)`, return `(S, A)` (the provenance is ignored).
fn as_result(atom: &Atom) -> Option<(Atom, Atom)> {
    if let Atom::Expression(e) = atom {
        let cs = e.children();
        if cs.len() == 4 {
            if let Atom::Symbol(s) = &cs[0] {
                if s.name() == "result" {
                    return Some((cs[1].clone(), cs[3].clone()));
                }
            }
        }
    }
    None
}

/// `(exec ..)` path prefix: `Arity(4)` then the `exec` symbol.
fn exec_prefix() -> Vec<u8> {
    let mut prefix = vec![item_byte(Tag::Arity(4))];
    prefix.extend_from_slice(&symbol("exec"));
    prefix
}

/// Count stored paths that are *not* `(exec ..)` records (the derived facts plus
/// the persistent step facts). These only accumulate, so a stable count across a
/// pump round is a fixpoint for either reduction scheme.
fn fact_count(kernel: &KernelSpace) -> usize {
    let prefix = exec_prefix();
    kernel.paths().iter().filter(|p| !p.starts_with(&prefix)).count()
}

/// The self-perpetuating driver:
/// `(exec drive (, ((step $r) $pat $tpl) (exec drive $dp $dt))
///              (, (exec $r $pat $tpl)   (exec drive $dp $dt)))`.
fn build_driver() -> Vec<u8> {
    // Pattern factors (variables in first-occurrence order: r,pat,tpl,dp,dt).
    let step_r = expr(&[&symbol("step"), &new_var()]); // (step $r)
    let f1 = expr(&[&step_r, &new_var(), &new_var()]); // ((step $r) $pat $tpl)
    let f2 = expr(&[&symbol("exec"), &symbol("drive"), &new_var(), &new_var()]); // (exec drive $dp $dt)
    // Template factors (references, 0-based).
    let t1 = expr(&[&symbol("exec"), &var_ref(0), &var_ref(1), &var_ref(2)]); // (exec $r $pat $tpl)
    let t2 = expr(&[&symbol("exec"), &symbol("drive"), &var_ref(3), &var_ref(4)]); // (exec drive $dp $dt)
    exec(&symbol("drive"), &[&f1, &f2], &[&t1, &t2])
}

/// Sorted set of stored paths that are `(eval ...)` records.
fn eval_paths(kernel: &KernelSpace, prefix: &[u8]) -> Vec<Vec<u8>> {
    let mut out: Vec<Vec<u8>> = kernel
        .paths()
        .into_iter()
        .filter(|p| p.starts_with(prefix))
        .collect();
    out.sort();
    out
}

/// If `atom` is `(eval <prov> E)`, return `E`.
fn as_eval(atom: &Atom) -> Option<Atom> {
    if let Atom::Expression(e) = atom {
        let cs = e.children();
        // `(eval <prov> <term>)`: ignore the provenance, return the term.
        if cs.len() == 3 {
            if let Atom::Symbol(s) = &cs[0] {
                if s.name() == "eval" {
                    return Some(cs[2].clone());
                }
            }
        }
    }
    None
}

/// Head symbol of an equation LHS (`(f ...)` -> `f`, or a bare symbol).
fn head_symbol(lhs: &Atom) -> Option<String> {
    match lhs {
        Atom::Symbol(s) => Some(s.name().to_string()),
        Atom::Expression(e) => match e.children().first() {
            Some(Atom::Symbol(s)) => Some(s.name().to_string()),
            _ => None,
        },
        _ => None,
    }
}

/// Whether any function-headed expression appears strictly below `atom`'s root
/// (i.e. reduction would have to descend under a constructor).
fn has_function_below_root(atom: &Atom, functions: &HashSet<String>) -> bool {
    match atom {
        Atom::Expression(e) => e
            .children()
            .iter()
            .any(|c| contains_function_headed(c, functions)),
        _ => false,
    }
}

fn contains_function_headed(atom: &Atom, functions: &HashSet<String>) -> bool {
    match atom {
        Atom::Expression(e) => {
            let head_is_fn = matches!(e.children().first(), Some(Atom::Symbol(s)) if functions.contains(s.name()));
            head_is_fn
                || e.children()
                    .iter()
                    .any(|c| contains_function_headed(c, functions))
        }
        _ => false,
    }
}

/// Whether `atom` contains a grounded atom that is executable (a grounded op
/// like `+`/`match`, as opposed to an inert value like `42`).
fn has_executable_grounded(atom: &Atom) -> bool {
    match atom {
        Atom::Grounded(g) => g.as_grounded().as_execute().is_some(),
        Atom::Expression(e) => e.children().iter().any(has_executable_grounded),
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn rule(lhs: Atom, rhs: Atom) -> (Atom, Atom) {
        (lhs, rhs)
    }

    fn reduce_to_strings(program: &MorkProgram, expr: &Atom) -> Vec<String> {
        match program.reduce(expr, &Budget { max_steps: 100_000, max_results: usize::MAX, deadline: None }) {
            ReduceOutcome::Reduced(rs) => {
                let mut v: Vec<String> = rs.iter().map(|a| a.to_string()).collect();
                v.sort();
                v
            }
            ReduceOutcome::Deopt(r) => panic!("unexpected deopt: {r:?}"),
        }
    }

    #[test]
    fn identity() {
        let p = MorkProgram::compile(&[rule(
            Atom::expr([Atom::sym("id"), Atom::var("x")]),
            Atom::var("x"),
        )]);
        assert_eq!(p.strategy, Strategy::TopLevel);
        assert_eq!(reduce_to_strings(&p, &Atom::expr([Atom::sym("id"), Atom::sym("A")])), vec!["A"]);
    }

    #[test]
    fn chain() {
        let p = MorkProgram::compile(&[
            rule(Atom::expr([Atom::sym("f"), Atom::var("x")]), Atom::expr([Atom::sym("g"), Atom::var("x")])),
            rule(Atom::expr([Atom::sym("g"), Atom::var("x")]), Atom::var("x")),
        ]);
        assert_eq!(p.strategy, Strategy::TopLevel);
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
        // f -> g, f -> h, g -> A, h -> A: two distinct derivations both reach A,
        // so MeTTa yields [A, A]. Provenance keeps both (a set would dedup to [A]).
        let p = MorkProgram::compile(&[
            rule(Atom::expr([Atom::sym("f")]), Atom::expr([Atom::sym("g")])),
            rule(Atom::expr([Atom::sym("f")]), Atom::expr([Atom::sym("h")])),
            rule(Atom::expr([Atom::sym("g")]), Atom::sym("A")),
            rule(Atom::expr([Atom::sym("h")]), Atom::sym("A")),
        ]);
        assert_eq!(p.strategy, Strategy::TopLevel);
        assert_eq!(reduce_to_strings(&p, &Atom::expr([Atom::sym("f")])), vec!["A", "A"]);
    }

    #[test]
    fn duplicate_rule_preserves_multiplicity() {
        // Two identical rules f -> A: MeTTa yields [A, A].
        let p = MorkProgram::compile(&[
            rule(Atom::expr([Atom::sym("f")]), Atom::sym("A")),
            rule(Atom::expr([Atom::sym("f")]), Atom::sym("A")),
        ]);
        assert_eq!(p.strategy, Strategy::TopLevel);
        assert_eq!(reduce_to_strings(&p, &Atom::expr([Atom::sym("f")])), vec!["A", "A"]);
    }

    fn count_program() -> MorkProgram {
        // count Z = Z ; count (S n) = S (count n) -- descends under S.
        MorkProgram::compile(&[
            rule(Atom::expr([Atom::sym("count"), Atom::sym("Z")]), Atom::sym("Z")),
            rule(
                Atom::expr([Atom::sym("count"), Atom::expr([Atom::sym("S"), Atom::var("n")])]),
                Atom::expr([Atom::sym("S"), Atom::expr([Atom::sym("count"), Atom::var("n")])]),
            ),
        ])
    }

    fn s(n: usize) -> Atom {
        let mut a = Atom::sym("Z");
        for _ in 0..n {
            a = Atom::expr([Atom::sym("S"), a]);
        }
        a
    }

    #[test]
    fn recursion_reduces_via_relational() {
        // count needs descent under the S constructor -> relational scheme.
        let p = count_program();
        assert_eq!(p.strategy, Strategy::Relational, "count should use the relational scheme");
        assert_eq!(reduce_to_strings(&p, &Atom::expr([Atom::sym("count"), s(0)])), vec!["Z"]);
        assert_eq!(
            reduce_to_strings(&p, &Atom::expr([Atom::sym("count"), s(3)])),
            vec![s(3).to_string()]
        );
    }

    #[test]
    fn append_reduces_via_relational() {
        // append Nil ys = ys ; append (Cons x xs) ys = Cons x (append xs ys)
        let p = MorkProgram::compile(&[
            rule(
                Atom::expr([Atom::sym("append"), Atom::sym("Nil"), Atom::var("ys")]),
                Atom::var("ys"),
            ),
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
        assert_eq!(p.strategy, Strategy::Relational);
        // append (Cons a Nil) (Cons b Nil) = (Cons a (Cons b Nil))
        let input = Atom::expr([
            Atom::sym("append"),
            Atom::expr([Atom::sym("Cons"), Atom::sym("a"), Atom::sym("Nil")]),
            Atom::expr([Atom::sym("Cons"), Atom::sym("b"), Atom::sym("Nil")]),
        ]);
        assert_eq!(reduce_to_strings(&p, &input), vec!["(Cons a (Cons b Nil))"]);
    }

    #[test]
    fn nested_call_argument_deopts() {
        // (count (count Z)) needs the inner call evaluated first -> deopt.
        let p = count_program();
        let input = Atom::expr([Atom::sym("count"), Atom::expr([Atom::sym("count"), Atom::sym("Z")])]);
        assert!(matches!(p.reduce(&input, &Budget::unbounded()), ReduceOutcome::Deopt(_)));
    }

    #[test]
    fn top_level_recursion_preserves_multiplicity() {
        // pick recurses at the RHS root (no descent), so it is top-level. Its
        // base rules overlap, so it is nondeterministic; the provenance-tagged
        // TopLevel scheme handles it: (pick (Cons a Nil)) -> [A, B].
        let p = MorkProgram::compile(&[
            rule(Atom::expr([Atom::sym("pick"), Atom::sym("Nil")]), Atom::sym("A")),
            rule(Atom::expr([Atom::sym("pick"), Atom::sym("Nil")]), Atom::sym("B")),
            rule(
                Atom::expr([Atom::sym("pick"), Atom::expr([Atom::sym("Cons"), Atom::var("x"), Atom::var("xs")])]),
                Atom::expr([Atom::sym("pick"), Atom::var("xs")]),
            ),
        ]);
        assert_eq!(p.strategy, Strategy::TopLevel);
        let input = Atom::expr([Atom::sym("pick"), Atom::expr([Atom::sym("Cons"), Atom::sym("a"), Atom::sym("Nil")])]);
        assert_eq!(reduce_to_strings(&p, &input), vec!["A", "B"]);
    }

    #[test]
    fn nondeterministic_descent_preserves_multiplicity() {
        // gen descends under the C constructor *and* its base rules overlap, so
        // it is nondeterministic descent. The unified relational scheme keeps the
        // multiplicity: (gen Z) -> [A, B]; (gen (S Z)) -> [(C A), (C B)].
        let p = MorkProgram::compile(&[
            rule(Atom::expr([Atom::sym("gen"), Atom::sym("Z")]), Atom::sym("A")),
            rule(Atom::expr([Atom::sym("gen"), Atom::sym("Z")]), Atom::sym("B")),
            rule(
                Atom::expr([Atom::sym("gen"), Atom::expr([Atom::sym("S"), Atom::var("n")])]),
                Atom::expr([Atom::sym("C"), Atom::expr([Atom::sym("gen"), Atom::var("n")])]),
            ),
        ]);
        assert_eq!(p.strategy, Strategy::Relational);
        assert_eq!(reduce_to_strings(&p, &Atom::expr([Atom::sym("gen"), s(0)])), vec!["A", "B"]);
        assert_eq!(
            reduce_to_strings(&p, &Atom::expr([Atom::sym("gen"), s(1)])),
            vec!["(C A)", "(C B)"]
        );
    }

    #[test]
    fn multi_call_descent_reduces() {
        // mapdouble: RHS (Cons (double $x) (mapdouble $xs)) has two calls under
        // the Cons constructor -- the multi-call (k=2) combine.
        let p = MorkProgram::compile(&[
            rule(
                Atom::expr([Atom::sym("double"), Atom::var("x")]),
                Atom::expr([Atom::sym("S"), Atom::expr([Atom::sym("S"), Atom::var("x")])]),
            ),
            rule(Atom::expr([Atom::sym("mapdouble"), Atom::sym("Nil")]), Atom::sym("Nil")),
            rule(
                Atom::expr([
                    Atom::sym("mapdouble"),
                    Atom::expr([Atom::sym("Cons"), Atom::var("x"), Atom::var("xs")]),
                ]),
                Atom::expr([
                    Atom::sym("Cons"),
                    Atom::expr([Atom::sym("double"), Atom::var("x")]),
                    Atom::expr([Atom::sym("mapdouble"), Atom::var("xs")]),
                ]),
            ),
        ]);
        assert_eq!(p.strategy, Strategy::Relational);
        // mapdouble (Cons Z (Cons (S Z) Nil)) = (Cons (S (S Z)) (Cons (S (S (S Z))) Nil))
        let input = Atom::expr([
            Atom::sym("mapdouble"),
            Atom::expr([Atom::sym("Cons"), s(0), Atom::expr([Atom::sym("Cons"), s(1), Atom::sym("Nil")])]),
        ]);
        assert_eq!(
            reduce_to_strings(&p, &input),
            vec!["(Cons (S (S Z)) (Cons (S (S (S Z))) Nil))"]
        );
    }

    #[test]
    fn multi_call_cartesian_multiplicity() {
        // (mk) = (P (g) (g)) with g -> {A, B}: two independent nondeterministic
        // calls under the P constructor -> cartesian product of 4 results.
        let p = MorkProgram::compile(&[
            rule(Atom::expr([Atom::sym("g")]), Atom::sym("A")),
            rule(Atom::expr([Atom::sym("g")]), Atom::sym("B")),
            rule(
                Atom::expr([Atom::sym("mk")]),
                Atom::expr([Atom::sym("P"), Atom::expr([Atom::sym("g")]), Atom::expr([Atom::sym("g")])]),
            ),
        ]);
        assert_eq!(p.strategy, Strategy::Relational);
        assert_eq!(
            reduce_to_strings(&p, &Atom::expr([Atom::sym("mk")])),
            vec!["(P A A)", "(P A B)", "(P B A)", "(P B B)"]
        );
    }

    #[test]
    fn notreducible_subgoal_kept() {
        // double is undefined for Z's shape here: mapself keeps the call as-is.
        // (= (wrapall Nil) Nil) (= (wrapall (Cons x xs)) (Cons (undef x) (wrapall xs)))
        // undef has no rule -> (undef a) is NotReducible -> stays in the result.
        let p = MorkProgram::compile(&[
            rule(Atom::expr([Atom::sym("wrapall"), Atom::sym("Nil")]), Atom::sym("Nil")),
            rule(
                Atom::expr([
                    Atom::sym("wrapall"),
                    Atom::expr([Atom::sym("Cons"), Atom::var("x"), Atom::var("xs")]),
                ]),
                Atom::expr([
                    Atom::sym("Cons"),
                    Atom::expr([Atom::sym("undef"), Atom::var("x")]),
                    Atom::expr([Atom::sym("wrapall"), Atom::var("xs")]),
                ]),
            ),
        ]);
        assert_eq!(p.strategy, Strategy::Relational);
        let input = Atom::expr([Atom::sym("wrapall"), Atom::expr([Atom::sym("Cons"), Atom::sym("a"), Atom::sym("Nil")])]);
        assert_eq!(reduce_to_strings(&p, &input), vec!["(Cons (undef a) Nil)"]);
    }

    #[test]
    fn nested_call_argument_still_deopts() {
        // With `double` a defined function, (double (double $x)) has a
        // function-headed argument (call-by-value/nested) -> out of scope -> deopt.
        let p = MorkProgram::compile(&[
            rule(
                Atom::expr([Atom::sym("double"), Atom::var("x")]),
                Atom::expr([Atom::sym("S"), Atom::var("x")]),
            ),
            rule(
                Atom::expr([Atom::sym("twice"), Atom::var("x")]),
                Atom::expr([Atom::sym("double"), Atom::expr([Atom::sym("double"), Atom::var("x")])]),
            ),
        ]);
        assert_eq!(p.strategy, Strategy::Unsupported);
    }
}
