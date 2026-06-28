//! Built-in differential scenarios.
//!
//! These are pure first-order equation programs that reduce purely via Space
//! queries, so they exercise real evaluation identically under RG and RM without
//! depending on a loaded stdlib. Scenarios expected to diverge today (the
//! standard we have not yet met) are listed in `corpus/expected_fail.txt`.

use std::fs;
use std::path::Path;

use crate::runner::SourceScenario;

/// Default location of the imported Hyperon regression scripts.
pub const REGRESSIONS_DIR: &str = "corpus/hyperon_regressions";

/// Load every `*.metta` script under `dir` as a scenario (id = `regression.<stem>`).
/// Returns an empty vector if the directory is missing.
pub fn regressions(dir: impl AsRef<Path>) -> Vec<SourceScenario> {
    let mut out = Vec::new();
    let Ok(entries) = fs::read_dir(dir.as_ref()) else {
        return out;
    };
    let mut paths: Vec<_> = entries
        .flatten()
        .map(|e| e.path())
        .filter(|p| p.extension().map_or(false, |ext| ext == "metta"))
        .collect();
    paths.sort();
    for path in paths {
        if let Ok(source) = fs::read_to_string(&path) {
            let stem = path
                .file_stem()
                .and_then(|s| s.to_str())
                .unwrap_or("unknown");
            out.push(SourceScenario::new(format!("regression.{stem}"), source));
        }
    }
    out
}

/// Return the built-in symbolic-subset scenarios.
pub fn builtin() -> Vec<SourceScenario> {
    let mut scenarios = vec![
        SourceScenario::new("sym.identity", "(= (id $x) $x)\n!(id A)"),
        SourceScenario::new(
            "sym.const",
            "(= (k $x $y) $x)\n!(k A B)",
        ),
        SourceScenario::new(
            "sym.nondeterminism",
            "(= (choose) A)\n(= (choose) B)\n!(choose)",
        ),
        // Grounded multi-result op: superpose expands a tuple into a multiset.
        SourceScenario::new("sym.superpose", "!(superpose (A B C))"),
        // Multiplicity (Phase 10.3a): two distinct derivations both reach A, so
        // the result multiset is [A, A]. A set-based store would collapse to [A];
        // provenance-tagged eval facts keep both.
        SourceScenario::new(
            "sym.diamond",
            "(= (f) (g))\n(= (f) (h))\n(= (g) A)\n(= (h) A)\n!(f)",
        ),
        SourceScenario::new(
            "sym.dup",
            "(= (twice) A)\n(= (twice) A)\n!(twice)",
        ),
        SourceScenario::new(
            "sym.chain",
            "(= (f $x) (g $x))\n(= (g $x) $x)\n!(f A)",
        ),
        SourceScenario::new(
            "sym.repeated-var",
            "(= (pair $x $x) (same $x))\n!(pair A A)",
        ),
        SourceScenario::new(
            "sym.no-match",
            "(= (h A) B)\n!(h C)",
        ),
        SourceScenario::new(
            "sym.recursion",
            "(= (count Z) Z)\n(= (count (S $n)) (S (count $n)))\n!(count (S (S Z)))",
        ),
        // Structural recursion that descends under a constructor (Phase 10.2c
        // relational reduction): the recursive call sits under `S`/`Cons`.
        SourceScenario::new(
            "sym.length",
            "(= (length Nil) Z)\n\
             (= (length (Cons $x $xs)) (S (length $xs)))\n\
             !(length (Cons a (Cons b Nil)))",
        ),
        SourceScenario::new(
            "sym.append",
            "(= (append Nil $ys) $ys)\n\
             (= (append (Cons $x $xs) $ys) (Cons $x (append $xs $ys)))\n\
             !(append (Cons a Nil) (Cons b Nil))",
        ),
        // Multi-call descent (Phase 10.3b): the RHS evaluates two calls under
        // the Cons constructor -- a (k=2)-factor combine join.
        SourceScenario::new(
            "sym.map",
            "(= (double $x) (S (S $x)))\n\
             (= (mapdouble Nil) Nil)\n\
             (= (mapdouble (Cons $x $xs)) (Cons (double $x) (mapdouble $xs)))\n\
             !(mapdouble (Cons Z (Cons (S Z) Nil)))",
        ),
        // Nondeterministic descent (Phase 10.3b): overlapping base rules under a
        // constructor-wrapped recursive call. (gen (S Z)) -> [(C A), (C B)].
        SourceScenario::new(
            "sym.nondet-descent",
            "(= (gen Z) A)\n(= (gen Z) B)\n(= (gen (S $n)) (C (gen $n)))\n!(gen (S Z))",
        ),
        // Cartesian multiplicity (Phase 10.3b): two independent nondeterministic
        // calls under P -> 4 results.
        SourceScenario::new(
            "sym.cartesian",
            "(= (g) A)\n(= (g) B)\n(= (mk) (P (g) (g)))\n!(mk)",
        ),
        // Call-by-value composition (Phase 10.3c): the argument is itself a
        // function call, so it must be evaluated before the outer rule applies.
        SourceScenario::new(
            "sym.compose",
            "(= (g $x) (S $x))\n(= (f (S $y)) (got $y))\n!(f (g Z))",
        ),
        // Nondeterministic composition: the evaluated argument fans out.
        SourceScenario::new(
            "sym.compose-nondet",
            "(= (g) A)\n(= (g) B)\n(= (h $x) (w $x))\n!(h (g))",
        ),
        // Evaluation under a (non-function) constructor.
        SourceScenario::new(
            "sym.eval-under-cons",
            "(= (g) A)\n!(Cons (g) Nil)",
        ),
        // Composition where the evaluated argument does not match -> NotReducible.
        SourceScenario::new(
            "sym.compose-nomatch",
            "(= (g) X)\n(= (f (S $y)) ok)\n!(f (g))",
        ),
        // Grounded primitives: exercises the grounded registry round-trip.
        SourceScenario::new(
            "gnd.value-eq",
            "(= (wrap $x) (wrapped $x))\n!(wrap 42)",
        ),
        // Pure grounded ops (Phase 10.4): arithmetic/comparison execute in-MORK
        // via the host-call bridge. No grounded-value pattern matching (the kernel
        // matches bytes, not grounded equality), so values only bind and compute.
        SourceScenario::new(
            "gnd.inc",
            "(= (myinc $x) (+ $x 1))\n!(myinc 5)",
        ),
        SourceScenario::new(
            "gnd.sum-list",
            "(= (mysum Nil) 0)\n\
             (= (mysum (Cons $x $xs)) (+ $x (mysum $xs)))\n\
             !(mysum (Cons 1 (Cons 2 (Cons 3 Nil))))",
        ),
        SourceScenario::new(
            "gnd.cmp",
            "(= (mylt $a $b) (< $a $b))\n!(mylt 1 2)",
        ),
        // Effectful grounded ops (Phase 10.4): add-atom/remove-atom on &self are
        // deferred as a SpaceDelta and committed atomically.
        SourceScenario::new(
            "eff.assert",
            "!(add-atom &self (fact A))\n!(add-atom &self (fact B))",
        ),
        SourceScenario::new(
            "eff.remove",
            "(rel x)\n!(remove-atom &self (rel x))",
        ),
        // Conjunctive joins via `match &self (, ...)`: route a multi-pattern
        // query through the backend space (GroundingSpace vs the native join).
        SourceScenario::new(
            "join.grandparent",
            "(parent a b)\n(parent b c)\n(parent b d)\n\
             !(match &self (, (parent $x $y) (parent $y $z)) (gp $x $z))",
        ),
        SourceScenario::new(
            "join.triangle",
            "(e 1 2)\n(e 2 3)\n(e 3 1)\n\
             !(match &self (, (e $a $b) (e $b $c) (e $c $a)) (tri $a $b $c))",
        ),
        SourceScenario::new(
            "join.star",
            "(link c x)\n(link c y)\n(link c z)\n\
             !(match &self (, (link $h $p) (link $h $q)) (pair $p $q))",
        ),
        SourceScenario::new(
            "join.anchored-empty",
            "(e a b)\n(e b c)\n\
             !(match &self (, (e a $m) (e $m missing)) (path a $m missing))",
        ),
    ];
    scenarios.sort_by(|a, b| a.id.cmp(&b.id));
    scenarios
}
