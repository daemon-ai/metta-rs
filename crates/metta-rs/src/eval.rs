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

use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use hyperon_atom::gnd::bool::Bool;
use hyperon_atom::{Atom, ExecError};

/// Reduction-step budget (an infinite-loop guard): beyond this many rule
/// applications / grounded executions, deopt. The evaluator itself is iterative
/// (heap work-stacks), so there is no native recursion-depth limit -- arbitrarily
/// deep structural recursion reduces without stack overflow.
const MAX_STEPS: usize = 100_000_000;

/// Grounded ops the native evaluator may execute itself: side-effect-free,
/// space-independent arithmetic / comparison / boolean ops. Matched on the
/// grounded op's `Display` name. `==` is included explicitly because its type is
/// generic (`(-> $t $t Bool)`), so a type-based purity check would reject it even
/// though it is pure. Anything not listed deopts (it might be effectful, a space
/// query, or otherwise unsafe to run or re-run off the reference path).
const PURE_OPS: &[&str] = &[
    "+", "-", "*", "/", "%", "<", ">", "<=", ">=", "==", "and", "or", "not", "xor",
];

/// An Rc-shared term: cloning and sub-term extraction are O(1) pointer bumps.
#[derive(Clone)]
enum Term {
    Sym(Rc<str>),
    /// A grounded atom (a value like `5`/`True`, or an operation like `+`/`==`).
    Gnd(Rc<Atom>),
    App(Rc<Vec<Term>>),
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
}

/// A compiled, head-indexed set of equational rules.
pub struct NativeEvaluator {
    rules: HashMap<String, Vec<Rule>>,
    /// Symbol heads the stdlib reduces via `=` rules that this evaluator does
    /// *not* model (e.g. `let`/`case`/`match`/`superpose`). Encountering one at a
    /// redex forces a deopt rather than mistaking it for an inert constructor.
    stdlib_heads: HashSet<String>,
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
            let rp = atom_to_pat(rhs, &mut vars)?;
            let head = match &lp {
                Pat::App(ps) => match ps.first() {
                    Some(Pat::Sym(s)) => s.to_string(),
                    _ => return None,
                },
                _ => return None,
            };
            rules.entry(head).or_default().push(Rule {
                lhs: lp,
                rhs: rp,
                nvars: vars.len(),
            });
        }
        Some(Self { rules, stdlib_heads })
    }

    /// Reduce a `bang` expression to normal form natively, or deopt.
    pub fn reduce(&self, bang: &Atom) -> NativeOutcome {
        let Some(term) = atom_to_term(bang) else {
            return NativeOutcome::Deopt; // variable in the query
        };
        match self.eval(&term) {
            Ok(result) => NativeOutcome::Reduced(vec![term_to_atom(&result)]),
            Err(()) => NativeOutcome::Deopt,
        }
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
        }
        let mut nf: HashSet<usize> = HashSet::new();
        let mut jobs: Vec<Job> = vec![Job::Eval(root.clone())];
        let mut vals: Vec<Term> = Vec::new();
        let mut steps = 0usize;

        while let Some(job) = jobs.pop() {
            match job {
                Job::Eval(t) => match &t {
                    Term::Sym(_) | Term::Gnd(_) => vals.push(t),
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
                        if steps > MAX_STEPS {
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
                                    if steps > MAX_STEPS {
                                        return Err(());
                                    }
                                    jobs.push(Job::Eval(result));
                                    continue;
                                }
                                GndStep::NotReducible => {
                                    nf.insert(Rc::as_ptr(k) as usize);
                                    vals.push(app);
                                    continue;
                                }
                                GndStep::Deopt => return Err(()),
                            }
                        }
                    }

                    // (c) An unmodeled stdlib function head must deopt (not be
                    //     mistaken for an inert constructor).
                    if let Some(h) = head_sym(&app) {
                        if self.stdlib_heads.contains(h) {
                            return Err(());
                        }
                    }

                    // (d) Otherwise a constructor / unreducible head: normal form.
                    if let Term::App(k) = &app {
                        nf.insert(Rc::as_ptr(k) as usize);
                    }
                    vals.push(app);
                }
            }
        }
        vals.pop().ok_or(())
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

/// Result of attempting a grounded execution at a redex.
enum GndStep {
    /// Replace the application with this (to be normalized).
    Reduced(Term),
    /// The op declined; the application is its own normal form.
    NotReducible,
    /// Out of the supported subset; deopt.
    Deopt,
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
        Pat::Var(i) => binds[*i].clone().expect("bound by a successful match"),
        Pat::Sym(s) => Term::Sym(Rc::clone(s)),
        Pat::Gnd(a) => Term::Gnd(Rc::new(a.clone())),
        Pat::App(ps) => Term::App(Rc::new(ps.iter().map(|p| subst(p, binds)).collect())),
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
    fn nondeterminism_deopts() {
        let rules = vec![
            (Atom::expr([Atom::sym("choose")]), Atom::sym("A")),
            (Atom::expr([Atom::sym("choose")]), Atom::sym("B")),
        ];
        let ev = NativeEvaluator::compile(&rules, no_stdlib()).unwrap();
        assert!(deopts(ev.reduce(&Atom::expr([Atom::sym("choose")]))));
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
        // `let` is a reducible stdlib head we do not model -> deopt (not treated
        // as an inert constructor, which would give a wrong answer).
        let mut stdlib = HashSet::new();
        stdlib.insert("let".to_string());
        let ev = NativeEvaluator::compile(&count_rules(), stdlib).unwrap();
        let ground_let = Atom::expr([Atom::sym("let"), Atom::sym("a"), Atom::sym("a"), Atom::sym("b")]);
        assert!(deopts(ev.reduce(&ground_let)));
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
