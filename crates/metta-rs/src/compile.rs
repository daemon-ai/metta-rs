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

use hyperon_atom::matcher::match_atoms;
use hyperon_atom::{Atom, VariableAtom};
use mork_expr::{byte_item, item_byte, Tag};

use crate::codec;
use crate::grounded::GroundedRegistry;
use crate::kernel_adapter::{exec, expr, new_var, symbol, var_ref, KernelSpace, MAX_TAG_VALUE};
use crate::reducer::{Budget, DeoptReason};

/// Reserved provenance leaf for a value (symbol/grounded) evaluating to itself.
const PROV_LEAF: &str = "pl";

/// Outcome of attempting a compiled reduction.
#[derive(Debug)]
pub enum ReduceOutcome {
    /// Reduced in the kernel to this result multiset.
    Reduced(Vec<Atom>),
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
    /// Max expression arity across the rules (lower bound for normalize rules).
    max_rule_arity: usize,
    /// Encoded self-perpetuating driver exec.
    driver: Vec<u8>,
}

impl MorkProgram {
    /// Compile equations `(lhs, rhs)`. Always succeeds; an unsupported program
    /// is recorded so `reduce` deopts.
    pub fn compile(equations: &[(Atom, Atom)]) -> Self {
        let pure = equations
            .iter()
            .all(|(lhs, rhs)| !has_executable_grounded(lhs) && !has_executable_grounded(rhs));

        let mut registry = GroundedRegistry::new();
        let mut rule_facts = Vec::new();
        let mut max_rule_arity = 0usize;
        let mut supported = pure;

        if supported {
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
        }

        Self {
            rules: equations.to_vec(),
            supported,
            registry,
            rule_facts,
            max_rule_arity,
            driver: build_driver(),
        }
    }

    /// Reduce `expr_atom` in the kernel, or deopt. `budget.max_steps` caps the
    /// total `metta_calculus` steps before giving up (deopt).
    pub fn reduce(&self, expr_atom: &Atom, budget: &Budget) -> ReduceOutcome {
        if !self.supported {
            return ReduceOutcome::Deopt(DeoptReason::NotCompiledYet);
        }
        if has_executable_grounded(expr_atom) {
            return ReduceOutcome::Deopt(DeoptReason::GroundedExecution);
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
        for fact in &self.rule_facts {
            kernel.insert_encoded(fact);
        }
        // Generic normalize + wnorm-combine for each arity 1..=k.
        for arity in 1..=k {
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
        if let Some(d) = self.pump(&mut kernel, chunk, budget, &registry) {
            return d;
        }
        self.extract(&kernel, &seed_bytes, expr_atom, &registry)
    }

    /// Pump to a fixpoint over the non-`exec` fact set, injecting leaf and
    /// NotReducible results from Rust between rounds. `Some(Deopt)` on budget
    /// overrun, else `None`.
    fn pump(
        &self,
        kernel: &mut KernelSpace,
        chunk: u64,
        budget: &Budget,
        registry: &GroundedRegistry,
    ) -> Option<ReduceOutcome> {
        let mut total = 0u64;
        loop {
            let before = fact_count(kernel);
            self.inject(kernel, registry);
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

    /// Inject (idempotent) the Rust-side transitions:
    /// - a symbol/grounded `(goal s)` -> `(redex s s pl)` (a leaf normalizes to
    ///   itself);
    /// - a `(redex g t p)` whose `t` matches no rule LHS -> `(result g p t)`
    ///   (NotReducible: the term is its own result).
    ///
    /// All inserts reuse stored byte-spans (never re-encode), so grounded values
    /// keep their interned identity.
    fn inject(&self, kernel: &mut KernelSpace, registry: &GroundedRegistry) {
        let goal_pfx = goal_prefix();
        let redex_pfx = redex_prefix();
        let paths = kernel.paths();
        let mut to_insert: Vec<Vec<u8>> = Vec::new();
        let leaf = symbol(PROV_LEAF);
        let redex_sym = symbol("redex");
        let result_sym = symbol("result");

        for path in &paths {
            if let Some(s_bytes) = path.strip_prefix(goal_pfx.as_slice()) {
                // A leaf subject is encoded as a `SymbolSize` (symbol or grounded
                // sentinel); an expression starts with an `Arity` tag.
                if matches!(s_bytes.first().map(|b| byte_item(*b)), Some(Tag::SymbolSize(_))) {
                    to_insert.push(expr(&[&redex_sym, s_bytes, s_bytes, &leaf]));
                }
            } else if let Some(rest) = path.strip_prefix(redex_pfx.as_slice()) {
                // rest = G ++ T ++ P
                let Some(glen) = span_len(rest, 0) else { continue };
                let Some(tlen) = span_len(rest, glen) else { continue };
                let g_bytes = &rest[..glen];
                let t_bytes = &rest[glen..glen + tlen];
                let p_bytes = &rest[glen + tlen..];
                let Ok(t) = codec::decode(t_bytes, registry) else { continue };
                if !self.reducible(&t) {
                    to_insert.push(expr(&[&result_sym, g_bytes, p_bytes, t_bytes]));
                }
            }
        }
        for fact in to_insert {
            kernel.insert_encoded(&fact);
        }
    }

    /// Extract every `(result input P A)` answer (distinct `P` -> multiplicity).
    /// No result -> `[input]` (a fully-irreducible input is its own result).
    fn extract(
        &self,
        kernel: &KernelSpace,
        seed_bytes: &[u8],
        input: &Atom,
        registry: &GroundedRegistry,
    ) -> ReduceOutcome {
        let mut subj_pfx = result_prefix();
        subj_pfx.extend_from_slice(seed_bytes);
        let mut results = Vec::new();
        for path in kernel.paths() {
            let Some(rest) = path.strip_prefix(subj_pfx.as_slice()) else {
                continue;
            };
            // rest = P ++ A; skip the provenance, decode the answer.
            let Some(plen) = span_len(rest, 0) else {
                return ReduceOutcome::Deopt(DeoptReason::Unsupported("bad provenance span".into()));
            };
            let Ok(answer) = codec::decode(&rest[plen..], registry) else {
                return ReduceOutcome::Deopt(DeoptReason::Unsupported("decode failed".into()));
            };
            results.push(answer);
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

/// Whether `atom` contains a grounded atom that is executable (a grounded op
/// like `+`/`match`, as opposed to an inert value like `42`).
fn has_executable_grounded(atom: &Atom) -> bool {
    match atom {
        Atom::Grounded(g) => g.as_grounded().as_execute().is_some(),
        Atom::Expression(e) => e.children().iter().any(has_executable_grounded),
        _ => false,
    }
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

    fn reduce_to_strings(program: &MorkProgram, expr: &Atom) -> Vec<String> {
        match program.reduce(expr, &Budget { max_steps: 200_000, max_results: usize::MAX, deadline: None }) {
            ReduceOutcome::Reduced(rs) => {
                let mut v: Vec<String> = rs.iter().map(|a| a.to_string()).collect();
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
}
