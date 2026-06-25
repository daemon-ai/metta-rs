//! Native fine-grained equational evaluator (T4).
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
//! Scope (correctness-preserving): the deterministic, symbolic equational subset.
//! Anything else -- nondeterminism (more than one rule matching at a redex),
//! grounded atoms, variables in the query, or recursion deeper than
//! [`MAX_DEPTH`] -- returns [`NativeOutcome::Deopt`] so the caller falls back to
//! the reference interpreter. Validated against the reference by the differential
//! suite; the supported subset can grow in later increments.

use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use hyperon_atom::Atom;

/// Reduction-step budget (an infinite-loop guard): beyond this many rule
/// applications, deopt. The evaluator itself is iterative (heap work-stacks),
/// so there is no native recursion-depth limit -- arbitrarily deep structural
/// recursion reduces without stack overflow.
const MAX_STEPS: usize = 100_000_000;

/// An Rc-shared term: cloning and sub-term extraction are O(1) pointer bumps.
#[derive(Clone)]
enum Term {
    Sym(Rc<str>),
    App(Rc<Vec<Term>>),
}

/// A rule pattern (variables are dense slot indices within one rule).
#[derive(Clone)]
enum Pat {
    Var(usize),
    Sym(Rc<str>),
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
}

impl NativeEvaluator {
    /// Compile `(lhs, rhs)` equations, head-indexed by the LHS's leading symbol.
    /// Returns `None` if any equation is not a symbolic `(head ...)` rule
    /// (e.g. grounded literals, or a non-application LHS) -- such programs are
    /// not in the supported subset.
    pub fn compile(equations: &[(Atom, Atom)]) -> Option<Self> {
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
        Some(Self { rules })
    }

    /// Reduce a ground `bang` expression to normal form natively, or deopt.
    pub fn reduce(&self, bang: &Atom) -> NativeOutcome {
        let Some(term) = atom_to_term(bang) else {
            return NativeOutcome::Deopt; // grounded/variable in the query
        };
        match self.eval(&term) {
            Ok(result) => NativeOutcome::Reduced(vec![term_to_atom(&result)]),
            Err(()) => NativeOutcome::Deopt,
        }
    }

    /// Iteratively normalize `root` to normal form (heap work-stacks, no native
    /// recursion). `Err(())` signals deopt (nondeterminism or the step budget).
    /// A `nf` set memoizes normal-form `Rc` pointers so an already-reduced
    /// sub-term costs O(1) -- this is what makes structural recursion linear.
    fn eval(&self, root: &Term) -> Result<Term, ()> {
        enum Job {
            // Normalize this term (push its result onto `vals`).
            Eval(Term),
            // Children of this App are now normalized on `vals`; rebuild + reduce.
            Build(Term),
        }
        let mut nf: HashSet<usize> = HashSet::new();
        let mut jobs: Vec<Job> = vec![Job::Eval(root.clone())];
        let mut vals: Vec<Term> = Vec::new();
        let mut steps = 0usize;

        while let Some(job) = jobs.pop() {
            match job {
                Job::Eval(t) => match &t {
                    Term::Sym(_) => vals.push(t),
                    Term::App(kids) => {
                        if nf.contains(&(Rc::as_ptr(kids) as usize)) {
                            vals.push(t); // already normal -> O(1)
                        } else {
                            // Call-by-value: evaluate children first, then rebuild.
                            jobs.push(Job::Build(t.clone()));
                            for k in kids.iter().rev() {
                                jobs.push(Job::Eval(k.clone()));
                            }
                        }
                    }
                },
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

                    // Apply a rule at the head, if the head is a defined function.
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
                    match applied {
                        Some(rhs) => {
                            steps += 1;
                            if steps > MAX_STEPS {
                                return Err(());
                            }
                            jobs.push(Job::Eval(rhs)); // normalize the result
                        }
                        None => {
                            if let Term::App(k) = &app {
                                nf.insert(Rc::as_ptr(k) as usize);
                            }
                            vals.push(app);
                        }
                    }
                }
            }
        }
        vals.pop().ok_or(())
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

/// Cheap "unchanged" check: same `Rc` (or equal symbol).
fn same(a: &Term, b: &Term) -> bool {
    match (a, b) {
        (Term::Sym(x), Term::Sym(y)) => Rc::ptr_eq(x, y) || x == y,
        (Term::App(x), Term::App(y)) => Rc::ptr_eq(x, y),
        _ => false,
    }
}

/// Structural term equality (for repeated-variable consistency), with an `Rc`
/// fast path.
fn term_eq(a: &Term, b: &Term) -> bool {
    match (a, b) {
        (Term::Sym(x), Term::Sym(y)) => x == y,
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
        Pat::App(ps) => Term::App(Rc::new(ps.iter().map(|p| subst(p, binds)).collect())),
    }
}

/// Iteratively convert an `Atom` to a `Term` (post-order, heap stack -- no
/// recursion, so a very deep input does not overflow). `None` if it contains a
/// variable or grounded atom (outside the supported subset).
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
                Atom::Expression(e) => {
                    let kids = e.children();
                    tasks.push(Task::Build(kids.len()));
                    for c in kids.iter().rev() {
                        tasks.push(Task::Visit(c));
                    }
                }
                _ => return None,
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
        Atom::Expression(e) => {
            let mut kids = Vec::with_capacity(e.children().len());
            for c in e.children() {
                kids.push(atom_to_pat(c, vars)?);
            }
            Some(Pat::App(kids))
        }
        // A grounded literal in a rule is outside the supported subset.
        _ => None,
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

    #[test]
    fn count_reduces_to_input_numeral() {
        let ev = NativeEvaluator::compile(&count_rules()).unwrap();
        let out = reduced(ev.reduce(&Atom::expr([Atom::sym("count"), s(8)])));
        assert_eq!(out, vec![s(8)]);
    }

    #[test]
    fn deep_recursion_reduces_natively() {
        let ev = NativeEvaluator::compile(&count_rules()).unwrap();
        // Realistic depth within the cap reduces natively (linearly).
        let out = reduced(ev.reduce(&Atom::expr([Atom::sym("count"), s(1000)])));
        assert_eq!(out, vec![s(1000)]);
    }

    // Note: the evaluator is iterative (no native-stack limit on reduction), but
    // the *result* is a Hyperon `Atom`, whose `Drop`/`PartialEq`/`Display` recurse
    // over depth -- a limit shared with the reference. So unit tests stay at a
    // depth that those downstream `Atom` operations handle.

    #[test]
    fn unreducible_head_returns_self() {
        let ev = NativeEvaluator::compile(&count_rules()).unwrap();
        // No rule for `foo`: normal form is the term itself.
        let foo = Atom::expr([Atom::sym("foo"), Atom::sym("a")]);
        assert_eq!(reduced(ev.reduce(&foo)), vec![foo]);
    }

    #[test]
    fn nondeterminism_deopts() {
        // Two rules match `(choose)` -> deopt.
        let rules = vec![
            (Atom::expr([Atom::sym("choose")]), Atom::sym("A")),
            (Atom::expr([Atom::sym("choose")]), Atom::sym("B")),
        ];
        let ev = NativeEvaluator::compile(&rules).unwrap();
        assert!(matches!(ev.reduce(&Atom::expr([Atom::sym("choose")])), NativeOutcome::Deopt));
    }

    #[test]
    fn grounded_in_query_deopts() {
        let ev = NativeEvaluator::compile(&count_rules()).unwrap();
        let g = Atom::expr([Atom::sym("count"), Atom::value(3i64)]);
        assert!(matches!(ev.reduce(&g), NativeOutcome::Deopt));
    }

    #[test]
    fn repeated_variable_consistency() {
        // (= (pair $x $x) (same $x)) ; (pair A A) -> (same A), (pair A B) -> self.
        let rules = vec![(
            Atom::expr([Atom::sym("pair"), Atom::var("x"), Atom::var("x")]),
            Atom::expr([Atom::sym("same"), Atom::var("x")]),
        )];
        let ev = NativeEvaluator::compile(&rules).unwrap();
        let same = ev.reduce(&Atom::expr([Atom::sym("pair"), Atom::sym("A"), Atom::sym("A")]));
        assert_eq!(reduced(same), vec![Atom::expr([Atom::sym("same"), Atom::sym("A")])]);
        let diff = Atom::expr([Atom::sym("pair"), Atom::sym("A"), Atom::sym("B")]);
        assert_eq!(reduced(ev.reduce(&diff)), vec![diff]);
    }
}
