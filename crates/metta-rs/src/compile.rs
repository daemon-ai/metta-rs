//! Phase 10.2b: compile pure `(= lhs rhs)` equations to self-driving MORK
//! exec-records and reduce in the kernel, for the **top-level-rewriting subset**.
//!
//! Reduction state is `(eval <term>)` facts in a scratch [`KernelSpace`]. Each
//! equation becomes a persistent step fact `((step rN) (, (eval <lhs>)) (, (eval
//! <rhs>)))`; a self-perpetuating driver exec promotes each step to a live
//! `(exec rN <pat> <tpl>)` (the kernel's `bc0` idiom) and re-emits itself, so the
//! kernel rewrites `(eval E)` -> `(eval E')` to a fixpoint. The Rust side pumps
//! `metta_calculus` in chunks until the eval-set is stable (or a budget), then
//! extracts the irreducible `(eval E)` (no rule LHS matches `E`) as results.
//!
//! Sound only for the subset where every rewrite stays at the top level (no
//! function call appears strictly below a constructor). `count`/`length` create
//! a redex under a constructor and are rejected here (-> deopt; that descent is
//! roadmap 10.2c). Only compiled with the `reducer` feature.

use std::collections::HashSet;

use hyperon_atom::matcher::match_atoms;
use hyperon_atom::Atom;
use mork_expr::{item_byte, Tag};

use crate::codec;
use crate::grounded::GroundedRegistry;
use crate::kernel_adapter::{comma, exec, expr, new_var, symbol, var_ref, KernelSpace};
use crate::reducer::{Budget, DeoptReason};

/// `(eval E)` path prefix: `Arity(2)` then the `eval` symbol.
fn eval_prefix() -> Vec<u8> {
    let mut prefix = vec![item_byte(Tag::Arity(2))];
    prefix.extend_from_slice(&symbol("eval"));
    prefix
}

/// Outcome of attempting a compiled reduction.
#[derive(Debug)]
pub enum ReduceOutcome {
    /// Reduced in the kernel to this result multiset.
    Reduced(Vec<Atom>),
    /// Not handled by the compiled path; the caller must use the reference.
    Deopt(DeoptReason),
}

/// A compiled pure-equality program for the top-level-rewriting subset.
pub struct MorkProgram {
    /// `(lhs, rhs)` of each equation, kept for the reducibility test.
    rules: Vec<(Atom, Atom)>,
    /// Head symbols that are functions (LHS heads).
    functions: HashSet<String>,
    /// Whether every rule is top-level-safe and pure (else `reduce` deopts).
    supported: bool,
    /// Grounded values interned while encoding rules (cloned per `reduce`).
    registry: GroundedRegistry,
    /// Encoded `((step rN) (, (eval lhs)) (, (eval rhs)))` facts.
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

        let supported = equations.iter().all(|(lhs, rhs)| {
            !has_function_below_root(rhs, &functions)
                && !has_executable_grounded(lhs)
                && !has_executable_grounded(rhs)
        });

        let mut registry = GroundedRegistry::new();
        let mut step_facts = Vec::new();
        if supported {
            for (i, (lhs, rhs)) in equations.iter().enumerate() {
                match compile_rule(i, lhs, rhs, &mut registry) {
                    Ok(fact) => step_facts.push(fact),
                    Err(_) => {
                        // An un-encodable rule (oversize, etc.) makes the whole
                        // program deopt rather than reduce with a missing rule.
                        return Self::unsupported(equations, functions);
                    }
                }
            }
        }

        Self {
            rules: equations.to_vec(),
            functions,
            supported,
            registry,
            step_facts,
            driver: build_driver(),
        }
    }

    fn unsupported(equations: &[(Atom, Atom)], functions: HashSet<String>) -> Self {
        Self {
            rules: equations.to_vec(),
            functions,
            supported: false,
            registry: GroundedRegistry::new(),
            step_facts: Vec::new(),
            driver: Vec::new(),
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

        // Seed the kernel: rules (step facts) + driver + the eval task.
        let mut kernel = KernelSpace::new();
        for fact in &self.step_facts {
            kernel.insert_encoded(fact);
        }
        kernel.insert_encoded(&self.driver);
        kernel.insert_encoded(&expr(&[&symbol("eval"), &seed_bytes]));

        // Pump metta_calculus in chunks until the eval-set stops growing.
        let chunk = (self.step_facts.len() as u64 * 4 + 64).max(64);
        let prefix = eval_prefix();
        let mut total = 0u64;
        loop {
            let before = eval_paths(&kernel, &prefix);
            kernel.run(&Budget {
                max_steps: chunk,
                max_results: usize::MAX,
                deadline: None,
            });
            total += chunk;
            let after = eval_paths(&kernel, &prefix);
            if after == before {
                break;
            }
            if total > budget.max_steps {
                return ReduceOutcome::Deopt(DeoptReason::Unsupported(
                    "reduction budget exceeded".into(),
                ));
            }
        }

        // Extract: an (eval E) whose E matches no rule LHS is a result.
        let mut results = Vec::new();
        for path in eval_paths(&kernel, &prefix) {
            let Ok(atom) = codec::decode(&path, &registry) else {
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

    /// Whether `e` matches some rule LHS (is a redex).
    fn reducible(&self, e: &Atom) -> bool {
        self.rules
            .iter()
            .any(|(lhs, _)| match_atoms(lhs, e).next().is_some())
    }
}

/// Encode one equation as a step fact `((step rN) (, (eval lhs)) (, (eval rhs)))`.
fn compile_rule(
    index: usize,
    lhs: &Atom,
    rhs: &Atom,
    registry: &mut GroundedRegistry,
) -> crate::error::Result<Vec<u8>> {
    let mut vars = Vec::new();
    let mut lhs_bytes = Vec::new();
    codec::encode_zero_based_into(lhs, &mut lhs_bytes, &mut vars, registry)?;
    let mut rhs_bytes = Vec::new();
    codec::encode_zero_based_into(rhs, &mut rhs_bytes, &mut vars, registry)?;

    let eval_lhs = expr(&[&symbol("eval"), &lhs_bytes]);
    let eval_rhs = expr(&[&symbol("eval"), &rhs_bytes]);
    let pattern = comma(&[&eval_lhs]);
    let template = comma(&[&eval_rhs]);
    let step_id = expr(&[&symbol("step"), &symbol(&format!("r{index}"))]);
    Ok(expr(&[&step_id, &pattern, &template]))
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

/// If `atom` is `(eval E)`, return `E`.
fn as_eval(atom: &Atom) -> Option<Atom> {
    if let Atom::Expression(e) = atom {
        let cs = e.children();
        if cs.len() == 2 {
            if let Atom::Symbol(s) = &cs[0] {
                if s.name() == "eval" {
                    return Some(cs[1].clone());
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
        assert!(p.supported);
        assert_eq!(reduce_to_strings(&p, &Atom::expr([Atom::sym("id"), Atom::sym("A")])), vec!["A"]);
    }

    #[test]
    fn chain() {
        let p = MorkProgram::compile(&[
            rule(Atom::expr([Atom::sym("f"), Atom::var("x")]), Atom::expr([Atom::sym("g"), Atom::var("x")])),
            rule(Atom::expr([Atom::sym("g"), Atom::var("x")]), Atom::var("x")),
        ]);
        assert!(p.supported);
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
    fn recursion_deopts() {
        // count needs descent under the S constructor -> unsupported.
        let p = MorkProgram::compile(&[
            rule(Atom::expr([Atom::sym("count"), Atom::sym("Z")]), Atom::sym("Z")),
            rule(
                Atom::expr([Atom::sym("count"), Atom::expr([Atom::sym("S"), Atom::var("n")])]),
                Atom::expr([Atom::sym("S"), Atom::expr([Atom::sym("count"), Atom::var("n")])]),
            ),
        ]);
        assert!(!p.supported, "count should be unsupported (descent)");
        assert!(matches!(
            p.reduce(&Atom::expr([Atom::sym("count"), Atom::sym("Z")]), &Budget::unbounded()),
            ReduceOutcome::Deopt(_)
        ));
    }
}
