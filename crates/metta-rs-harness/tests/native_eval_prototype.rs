//! T4 Step 1 - prototype + measurement gate.
//!
//! Hyperon's reducer is quadratic on fine-grained structural recursion: every
//! step deep-clones the O(k) sub-term (CowArray is a Vec, not Rc) for matching
//! and substitution, and re-queries the Space over the full term. This prototype
//! tests the thesis that a native evaluator with an **Rc-shared term
//! representation** + **normal-form memoization** + **head-indexed rule dispatch**
//! reduces the same programs in O(n): binding a sub-term is an Rc bump, an
//! already-normal sub-term re-evaluates in O(1), and rule lookup is O(1).
//!
//! It asserts identical results to the reference (RG) and that native scales
//! linearly while RG is super-linear. If this does not hold, T4 stops here.

use std::collections::{HashMap, HashSet};
use std::rc::Rc;
use std::time::Instant;

use hyperon_atom::Atom;
use metta_rs_harness::report::fit_scaling_exponent;
use metta_rs_harness::{run, Backend, EvalOutcome, SourceScenario};

// --- Rc-shared term representation (cheap clone, structural sharing) -----------

#[derive(Clone)]
enum Term {
    Sym(Rc<str>),
    App(Rc<Vec<Term>>),
}

#[derive(Clone)]
enum Pat {
    Var(usize),
    Sym(Rc<str>),
    App(Vec<Pat>),
}

fn atom_to_term(atom: &Atom) -> Option<Term> {
    match atom {
        Atom::Symbol(s) => Some(Term::Sym(Rc::from(s.name()))),
        Atom::Expression(e) => {
            let mut kids = Vec::with_capacity(e.children().len());
            for c in e.children() {
                kids.push(atom_to_term(c)?);
            }
            Some(Term::App(Rc::new(kids)))
        }
        _ => None, // variables/groundeds: unsupported in this prototype
    }
}

fn atom_to_pat(atom: &Atom, vars: &mut HashMap<String, usize>) -> Option<Pat> {
    match atom {
        Atom::Symbol(s) => Some(Pat::Sym(Rc::from(s.name()))),
        Atom::Variable(v) => {
            let n = vars.len();
            Some(Pat::Var(*vars.entry(v.name().to_string()).or_insert(n)))
        }
        Atom::Expression(e) => {
            let mut kids = Vec::with_capacity(e.children().len());
            for c in e.children() {
                kids.push(atom_to_pat(c, vars)?);
            }
            Some(Pat::App(kids))
        }
        _ => None,
    }
}

fn term_to_atom(t: &Term) -> Atom {
    match t {
        Term::Sym(s) => Atom::sym(&**s),
        Term::App(kids) => Atom::expr(kids.iter().map(term_to_atom).collect::<Vec<_>>()),
    }
}

fn head(t: &Term) -> Option<&str> {
    match t {
        Term::App(kids) => match kids.first() {
            Some(Term::Sym(s)) => Some(&**s),
            _ => None,
        },
        _ => None,
    }
}

struct Rule {
    lhs: Pat,
    rhs: Pat,
    nvars: usize,
}

/// A deterministic equational evaluator over Rc-shared terms with NF memoization.
struct NativeEval {
    rules: HashMap<String, Vec<Rule>>,
    nf: HashSet<usize>, // App Rc pointers known to be normal form
}

impl NativeEval {
    fn new(equations: &[(Atom, Atom)]) -> Option<Self> {
        let mut rules: HashMap<String, Vec<Rule>> = HashMap::new();
        for (lhs, rhs) in equations {
            let mut vars = HashMap::new();
            let lp = atom_to_pat(lhs, &mut vars)?;
            let rp = atom_to_pat(rhs, &mut vars)?;
            let h = match &lp {
                Pat::App(ps) => match ps.first() {
                    Some(Pat::Sym(s)) => s.to_string(),
                    _ => return None,
                },
                _ => return None,
            };
            rules.entry(h).or_default().push(Rule { lhs: lp, rhs: rp, nvars: vars.len() });
        }
        Some(Self { rules, nf: HashSet::new() })
    }

    fn matches(pat: &Pat, term: &Term, binds: &mut [Option<Term>]) -> bool {
        match (pat, term) {
            (Pat::Var(i), t) => {
                binds[*i] = Some(t.clone()); // linear patterns: O(1) Rc bump
                true
            }
            (Pat::Sym(a), Term::Sym(b)) => a == b,
            (Pat::App(ps), Term::App(ts)) => {
                ps.len() == ts.len() && ps.iter().zip(ts.iter()).all(|(p, t)| Self::matches(p, t, binds))
            }
            _ => false,
        }
    }

    fn subst(pat: &Pat, binds: &[Option<Term>]) -> Term {
        match pat {
            Pat::Var(i) => binds[*i].clone().unwrap(), // Rc bump
            Pat::Sym(s) => Term::Sym(Rc::clone(s)),
            Pat::App(ps) => Term::App(Rc::new(ps.iter().map(|p| Self::subst(p, binds)).collect())),
        }
    }

    fn eval(&mut self, term: &Term) -> Term {
        let Term::App(kids) = term else { return term.clone() };
        let ptr = Rc::as_ptr(kids) as usize;
        if self.nf.contains(&ptr) {
            return term.clone(); // already normal -> O(1)
        }
        // Call-by-value: evaluate children (NF-memo keeps NF children O(1)).
        let mut new_kids = Vec::with_capacity(kids.len());
        let mut changed = false;
        for k in kids.iter() {
            let ek = self.eval(k);
            if !same(&ek, k) {
                changed = true;
            }
            new_kids.push(ek);
        }
        let normalized: Term = if changed {
            Term::App(Rc::new(new_kids))
        } else {
            term.clone()
        };
        // Apply a rule at the head (deterministic: take the first match).
        if let Some(h) = head(&normalized) {
            if let Some(rs) = self.rules.get(h) {
                // borrow checker: clone the matched rule's rhs/nvars out first
                let mut applied: Option<Term> = None;
                for r in rs {
                    let mut binds = vec![None; r.nvars];
                    if Self::matches(&r.lhs, &normalized, &mut binds) {
                        applied = Some(Self::subst(&r.rhs, &binds));
                        break;
                    }
                }
                if let Some(rhs) = applied {
                    return self.eval(&rhs);
                }
            }
        }
        // No rule applied: `normalized` is in normal form.
        if let Term::App(k) = &normalized {
            self.nf.insert(Rc::as_ptr(k) as usize);
        }
        normalized
    }
}

fn same(a: &Term, b: &Term) -> bool {
    match (a, b) {
        (Term::Sym(x), Term::Sym(y)) => Rc::ptr_eq(x, y) || x == y,
        (Term::App(x), Term::App(y)) => Rc::ptr_eq(x, y),
        _ => false,
    }
}

// --- programs ------------------------------------------------------------------

fn peano_atom(n: usize) -> Atom {
    let mut a = Atom::sym("Z");
    for _ in 0..n {
        a = Atom::expr([Atom::sym("S"), a]);
    }
    a
}

fn peano_src(n: usize) -> String {
    let mut s = String::from("Z");
    for _ in 0..n {
        s = format!("(S {s})");
    }
    s
}

/// `count` program: equations + the bang input atom + RG source.
fn count_program(n: usize) -> (Vec<(Atom, Atom)>, Atom, String) {
    let eqs = vec![
        (Atom::expr([Atom::sym("count"), Atom::sym("Z")]), Atom::sym("Z")),
        (
            Atom::expr([Atom::sym("count"), Atom::expr([Atom::sym("S"), Atom::var("n")])]),
            Atom::expr([Atom::sym("S"), Atom::expr([Atom::sym("count"), Atom::var("n")])]),
        ),
    ];
    let bang = Atom::expr([Atom::sym("count"), peano_atom(n)]);
    let src = format!(
        "(= (count Z) Z)\n(= (count (S $n)) (S (count $n)))\n!(count {})\n",
        peano_src(n)
    );
    (eqs, bang, src)
}

fn native_eval(eqs: &[(Atom, Atom)], bang: &Atom) -> EvalOutcome {
    let mut ev = NativeEval::new(eqs).expect("supported program");
    let term = atom_to_term(bang).expect("supported atom");
    let result = ev.eval(&term);
    EvalOutcome::from_results(vec![vec![term_to_atom(&result)]])
}

/// Fast correctness gate (always run): native reduction equals the reference.
#[test]
fn native_count_matches_reference() {
    for n in [2usize, 5, 16] {
        let (eqs, bang, src) = count_program(n);
        let native = native_eval(&eqs, &bang);
        let rg = run(Backend::ReferenceGrounding, &SourceScenario::new("count", src));
        assert_eq!(native.results, rg.outcome.results, "n={n}: native vs RG result");
    }
}

/// The measured win (ignored by default -- the reference is quadratic and slow,
/// and timing is unreliable in debug; run with `--release -- --ignored
/// --nocapture`). Native scales ~linearly, the reference super-linearly.
#[test]
#[ignore = "slow/timing: quadratic reference; run with --release --ignored --nocapture"]
fn native_count_is_linear_and_faster() {
    let sizes = [64usize, 256, 1024];
    let mut native_pts = Vec::new();
    let mut rg_pts = Vec::new();
    eprintln!("{:>6} {:>12} {:>12}  speedup", "n", "native_us", "rg_us");
    for &n in &sizes {
        let (eqs, bang, src) = count_program(n);

        let t = Instant::now();
        let native = native_eval(&eqs, &bang);
        let native_us = t.elapsed().as_micros();

        let scn = SourceScenario::new("count", src);
        let t = Instant::now();
        let rg = run(Backend::ReferenceGrounding, &scn);
        let rg_us = t.elapsed().as_micros();

        assert_eq!(native.results, rg.outcome.results, "n={n}: native vs RG result");
        eprintln!(
            "{n:>6} {native_us:>12} {rg_us:>12}  {:.1}x",
            if native_us > 0 { rg_us as f64 / native_us as f64 } else { 0.0 }
        );
        native_pts.push((n as f64, native_us.max(1) as f64));
        rg_pts.push((n as f64, rg_us.max(1) as f64));
    }

    let native_exp = fit_scaling_exponent(&native_pts).unwrap();
    let rg_exp = fit_scaling_exponent(&rg_pts).unwrap();
    eprintln!("native exponent={native_exp:.2}, rg exponent={rg_exp:.2}");
    assert!(native_exp < 1.4, "native should scale ~linearly, got {native_exp:.2}");
    assert!(rg_exp > native_exp + 0.3, "RG should be materially super-linear vs native");
}
