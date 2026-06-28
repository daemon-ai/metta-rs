//! Phase 11 workload taxonomy: representative, scaled MeTTa programs spanning
//! the regimes the pipeline must serve, so the profiler can attribute cost per
//! workload class rather than on one slice. Each generator is a pure function of
//! a scale `n` and yields a [`SourceScenario`], so a profiling run is also a
//! correctness run (the same `run()` path).
//!
//! Classes:
//! - `recursion`   fine-grained symbolic structural recursion (Peano `count`).
//! - `arith`       control-flow + grounded arithmetic (`if`/`==`/`-` countdown).
//! - `relational`  KB `match` + a two-hop join over a chain of `n` edges.
//! - `bulk`        large load of `n` ground facts + one anchored lookup.
//! - `closure`     derivation that re-queries `&self` (closure-style recursion).

use crate::runner::SourceScenario;

/// A labeled workload class + scale, paired with its scenario.
pub struct Workload {
    pub class: &'static str,
    pub scale: u64,
    pub scenario: SourceScenario,
}

/// `(S (S ... Z))` with `depth` successors.
fn peano(depth: u64) -> String {
    let mut s = String::from("Z");
    for _ in 0..depth {
        s = format!("(S {s})");
    }
    s
}

/// Fine-grained symbolic structural recursion: `count` descends `n` successors,
/// rebuilding the numeral. No grounded ops -- pure rewrite/match work.
pub fn recursion(n: u64) -> SourceScenario {
    let src = format!(
        "(= (count Z) Z)\n(= (count (S $n)) (S (count $n)))\n!(count {})\n",
        peano(n)
    );
    SourceScenario {
        id: format!("tax.recursion.n{n}"),
        seed: 0,
        source: src,
        expected_count: Some(1),
        working_dir: None,
    }
}

/// Control-flow + grounded arithmetic: a countdown using `if`, `==`, `-` over a
/// grounded integer. Exercises the grounded-exec / interpreter control path.
pub fn arith(n: u64) -> SourceScenario {
    let src = format!(
        "(= (down $n) (if (== $n 0) done (down (- $n 1))))\n!(down {n})\n"
    );
    SourceScenario {
        id: format!("tax.arith.n{n}"),
        seed: 0,
        source: src,
        expected_count: Some(1),
        working_dir: None,
    }
}

/// Relational match + two-hop join over a chain of `n` edges
/// `(edge k k+1)`; the join `(, (edge $x $y) (edge $y $z))` yields `n-1` paths.
pub fn relational(n: u64) -> SourceScenario {
    let mut src = String::new();
    for i in 0..n {
        src.push_str(&format!("(edge n{i} n{})\n", i + 1));
    }
    src.push_str("!(match &self (, (edge $x $y) (edge $y $z)) (path $x $z))\n");
    let expected = if n >= 1 { (n - 1) as usize } else { 0 };
    SourceScenario {
        id: format!("tax.relational.n{n}"),
        seed: 0,
        source: src,
        expected_count: Some(expected),
        working_dir: None,
    }
}

/// Forward-chaining transitive closure -- the Engine C auto-router regime. A
/// chain of `n` edges `(edge kI kI+1)` plus an inlined `rule-engine`/`not_exist`
/// engine (the clean `not_exist HEAD == add-atom HEAD` idiom, copied from the
/// corpus's `very_simple_inference_engine`) that materializes `reach` = the
/// transitive closure of `edge` via two rules, then queries `(reach k0 $y)`.
///
/// Under TM-C this is recognized by `try_relational_materialize` and materialized
/// in-MORK set-at-a-time; under RG the engine forward-chains per match. The
/// reach-from-`k0` set is `{k1..kn}` (distinct), so `expected_count == n`. The
/// closure itself is `O(n^2)` facts, so the derivation cost -- and the in-MORK
/// advantage -- grows with `n`.
pub fn forward_chain(n: u64) -> SourceScenario {
    let mut src = String::new();
    // Inlined forward-chaining engine + negation-as-failure guard (corelib
    // supplies case/let/if-decons-expr/foldl-atom/cons-atom/and/mod-space!).
    src.push_str(concat!(
        "(= (not_exist $pattern) (let $s (mod-space! top) (unify $s $pattern False True)))\n",
        "(= (rule-bool $rule) (case ($rule) ((Empty True) ($_ False))))\n",
        "(= (rule-applicator $rules) (if-decons-expr $rules $head $tail ",
        "(let $res (rule-bool $head) (let $recres (rule-applicator $tail) (cons-atom $res $recres))) ()))\n",
        "(= (applic-checker $outs) (foldl-atom $outs True $a $b (and $a $b)))\n",
        "(= (rule-engine $rules) (if (applic-checker (rule-applicator $rules)) Empty (rule-engine $rules)))\n",
    ));
    // reach := transitive closure of edge (base + transitivity), clean set-insert.
    src.push_str(concat!(
        "(= (rule1) (match &self (edge $x $y) (if (not_exist (reach $x $y)) (add-atom &self (reach $x $y)) Empty)))\n",
        "(= (rule2) (match &self (, (reach $x $z) (edge $z $y)) (if (not_exist (reach $x $y)) (add-atom &self (reach $x $y)) Empty)))\n",
    ));
    for i in 0..n {
        src.push_str(&format!("(edge k{i} k{})\n", i + 1));
    }
    src.push_str("!(rule-engine (rule1 rule2))\n");
    src.push_str("!(match &self (reach k0 $y) $y)\n");
    SourceScenario {
        id: format!("tax.forward_chain.n{n}"),
        seed: 0,
        source: src,
        expected_count: Some(n as usize),
        working_dir: None,
    }
}

/// NAL deductive closure -- the Engine C regime expressed in NAL terms. A chain
/// of `n` inheritance judgements `(Inheritance cI cI+1)` plus the NAL-1 deduction
/// (transitivity) rule in the `not_exist`/`add-atom` set-insert idiom, driven by
/// `rule-engine` to a fixpoint, then a query `(Inheritance c0 $y)`.
///
/// This is the NAL analogue of [`forward_chain`]: `<a-->b>,<b-->c> |- <a-->c>`
/// closes the inheritance relation transitively. Under TM-C it is routed to the
/// in-MORK semi-naive engine (`try_relational_materialize`); under RG it forward
/// chains per match. The closure is `O(n^2)` facts and the reach-from-`c0` set is
/// `{c1..cn}` (distinct), so `expected_count == n` and the in-MORK advantage
/// grows with `n`.
pub fn nal_closure(n: u64) -> SourceScenario {
    let mut src = String::new();
    // Inlined forward-chaining engine + negation-as-failure guard (same as
    // `forward_chain`; corelib supplies case/let/if-decons-expr/foldl-atom/etc.).
    src.push_str(concat!(
        "(= (not_exist $pattern) (let $s (mod-space! top) (unify $s $pattern False True)))\n",
        "(= (rule-bool $rule) (case ($rule) ((Empty True) ($_ False))))\n",
        "(= (rule-applicator $rules) (if-decons-expr $rules $head $tail ",
        "(let $res (rule-bool $head) (let $recres (rule-applicator $tail) (cons-atom $res $recres))) ()))\n",
        "(= (applic-checker $outs) (foldl-atom $outs True $a $b (and $a $b)))\n",
        "(= (rule-engine $rules) (if (applic-checker (rule-applicator $rules)) Empty (rule-engine $rules)))\n",
    ));
    // NAL-1 deduction closure. Base assertions are `(Inh a b)`; the deductively
    // closed inheritance relation is `(Inheritance a b)`. rule1 lifts each base
    // edge; rule2 is NAL deduction extending the closure by one base edge
    // (`<a-->b>,<b-->c> |- <a-->c>`). Keeping base (`Inh`) distinct from derived
    // (`Inheritance`) is the clean set-materialization idiom the reference closes
    // to a true fixpoint (an in-place self-relation does not).
    src.push_str(concat!(
        "(= (rule1) (match &self (Inh $x $y) (if (not_exist (Inheritance $x $y)) (add-atom &self (Inheritance $x $y)) Empty)))\n",
        "(= (rule2) (match &self (, (Inheritance $x $z) (Inh $z $y)) (if (not_exist (Inheritance $x $y)) (add-atom &self (Inheritance $x $y)) Empty)))\n",
    ));
    for i in 0..n {
        src.push_str(&format!("(Inh c{i} c{})\n", i + 1));
    }
    src.push_str("!(rule-engine (rule1 rule2))\n");
    src.push_str("!(match &self (Inheritance c0 $y) $y)\n");
    SourceScenario {
        id: format!("tax.nal_closure.n{n}"),
        seed: 0,
        source: src,
        expected_count: Some(n as usize),
        working_dir: None,
    }
}

/// Truth-carrying NAL deductive closure -- the *valued* Engine C regime. Same
/// shape as [`nal_closure`] but each belief carries its `(stv f c)` truth: base
/// `(Edge cI cI+1 (stv 1.0 0.9))`, a `lift` rule into `(Belief (Inheritance ..)
/// tv)`, and a `deduce` rule that extends a belief by one base edge with the
/// truth computed by an inlined `Truth_Deduction`. The query selects the
/// best-confidence belief for `(Inheritance c0 cn)`.
///
/// Under TM-C the valued auto-router runs the belief closure (structural join in
/// Rust + truth via the reference); under RG the `rule-engine` forward-chains per
/// match. The chain has one path per pair, so each statement has one belief and
/// `best-confidence` is deterministic; the closure is `O(n^2)` beliefs, so the
/// advantage grows with `n`.
pub fn nal_closure_tv(n: u64) -> SourceScenario {
    let mut src = String::new();
    // Inlined forward-chaining engine + negation-as-failure guard.
    src.push_str(concat!(
        "(= (not_exist $pattern) (let $s (mod-space! top) (unify $s $pattern False True)))\n",
        "(= (rule-bool $rule) (case ($rule) ((Empty True) ($_ False))))\n",
        "(= (rule-applicator $rules) (if-decons-expr $rules $head $tail ",
        "(let $res (rule-bool $head) (let $recres (rule-applicator $tail) (cons-atom $res $recres))) ()))\n",
        "(= (applic-checker $outs) (foldl-atom $outs True $a $b (and $a $b)))\n",
        "(= (rule-engine $rules) (if (applic-checker (rule-applicator $rules)) Empty (rule-engine $rules)))\n",
    ));
    // Inlined NAL deduction truth function (self-contained; no import).
    src.push_str(
        "(= (Truth_Deduction (stv $f1 $c1) (stv $f2 $c2)) (stv (* $f1 $f2) (* (* $f1 $f2) (* $c1 $c2))))\n",
    );
    // Valued closure rules: lift base edges, then deduce (truth computed in head).
    src.push_str(concat!(
        "(= (lift) (match &self (Edge $a $b $t) (if (not_exist (Belief (Inheritance $a $b) $t)) (add-atom &self (Belief (Inheritance $a $b) $t)) Empty)))\n",
        "(= (deduce) (match &self (, (Belief (Inheritance $a $b) $tab) (Edge $b $c $tbc)) (let $t (Truth_Deduction $tab $tbc) (if (not_exist (Belief (Inheritance $a $c) $t)) (add-atom &self (Belief (Inheritance $a $c) $t)) Empty))))\n",
    ));
    // best-confidence selection over a statement's beliefs.
    src.push_str(concat!(
        "(= (conf-of (stv $f $c)) $c)\n",
        "(= (max-stv $best $rest) (if (== $rest ()) $best (let* (($h (car-atom $rest)) ($r (cdr-atom $rest))) (if (> (conf-of $h) (conf-of $best)) (max-stv $h $r) (max-stv $best $r)))))\n",
        "(= (best-confidence $stmt) (let $cands (collapse (match &self (Belief $stmt $tv) $tv)) (if (== $cands ()) None (max-stv (car-atom $cands) (cdr-atom $cands)))))\n",
    ));
    for i in 0..n {
        src.push_str(&format!("(Edge c{i} c{} (stv 1.0 0.9))\n", i + 1));
    }
    src.push_str("!(rule-engine (lift deduce))\n");
    src.push_str(&format!("!(best-confidence (Inheritance c0 c{n}))\n"));
    SourceScenario {
        id: format!("tax.nal_closure_tv.n{n}"),
        seed: 0,
        source: src,
        expected_count: Some(1),
        working_dir: None,
    }
}

/// In-loop truth *revision* closure -- the valued Engine C regime with
/// propagation. A "diamond ladder" over nodes `c0..cn`: span-1 edges
/// `c(k-1)->ck` and span-2 edges `c(k-2)->ck`, so every statement
/// `(Inheritance c0 ck)` (k>=2) is reachable by exactly two derivations whose
/// truths are *revised* (evidence-pooled) into one belief -- and that revised
/// belief feeds the deeper deductions (in-loop propagation). `(rb c0 cn)` asks
/// for the revised belief of the deepest statement.
///
/// The reference recurses over `rb`/`rb-deriv` per path, re-revising the whole
/// sub-fixpoint at every node (Fibonacci-fast -> exponential). Under TM-C the
/// auto-router recognizes the idiom and computes the revised-belief least
/// fixpoint by recompute-all rounds in Rust (polynomial). Every statement has at
/// most two derivations, so the revision fold is a single pairwise (exactly
/// commutative) combine -- the routed truth matches the reference byte-for-byte.
/// The query is one revised belief, so `expected_count == 1`.
pub fn nal_revision(n: u64) -> SourceScenario {
    let mut src = String::new();
    // Truth functions: deduction + revision (self-contained, no import).
    src.push_str(concat!(
        "(= (Truth_c2w $c) (/ $c (- 1 $c)))\n",
        "(= (Truth_w2c $w) (/ $w (+ $w 1)))\n",
        "(= (min $a $b) (if (< $a $b) $a $b))\n",
        "(= (max $a $b) (if (> $a $b) $a $b))\n",
        "(= (Truth_Deduction (stv $f1 $c1) (stv $f2 $c2)) (stv (* $f1 $f2) (* (* $f1 $f2) (* $c1 $c2))))\n",
        // Revision written without `let*` (subexpressions repeated) so the native
        // evaluator can compile it -- float-identical to the `let*` form (same
        // operands in the same order), but reducible without a reference fallback.
        "(= (Truth_Revision (stv $f1 $c1) (stv $f2 $c2)) (stv (min 1.0 (/ (+ (* (Truth_c2w $c1) $f1) (* (Truth_c2w $c2) $f2)) (+ (Truth_c2w $c1) (Truth_c2w $c2)))) (min 0.99 (max (max (Truth_w2c (+ (Truth_c2w $c1) (Truth_c2w $c2))) $c1) $c2))))\n",
    ));
    // Revised-belief recursion: a derivation is a base edge (lift) or a deduction
    // through an intermediate whose revised belief is computed recursively; `rb`
    // pools the (<=2) derivations via Truth_Revision (in-loop propagation).
    src.push_str(concat!(
        "(= (rb-deriv $a $c) (match &self (Edge $a $c $t) $t))\n",
        "(= (rb-deriv $a $c) (match &self (Edge $b $c $tbc) (Truth_Deduction (rb $a $b) $tbc)))\n",
        "(= (rb $a $c) (let $ds (collapse (rb-deriv $a $c)) (case $ds (( () (empty)) (($x) $x) (($x $y) (Truth_Revision $x $y))))))\n",
    ));
    // Diamond ladder: span-1 and span-2 edges with distinct truths.
    for k in 1..=n {
        src.push_str(&format!("(Edge c{} c{k} (stv 0.9 0.9))\n", k - 1));
    }
    for k in 2..=n {
        src.push_str(&format!("(Edge c{} c{k} (stv 0.8 0.8))\n", k - 2));
    }
    src.push_str(&format!("!(rb c0 c{n})\n"));
    SourceScenario {
        id: format!("tax.nal_revision.n{n}"),
        seed: 0,
        source: src,
        expected_count: Some(1),
        working_dir: None,
    }
}

/// Shared prelude for the N-way revision workloads: truth functions (deduction +
/// `let*`-free revision), a confidence-keyed insertion sort, an N-ary revision
/// fold (`foldl` over the sorted derivations), and the `rb`/`rb-deriv` recursion.
/// Pooling N derivations in a *canonical* (ascending-confidence) order makes the
/// fold deterministic, so the engine can match it byte-for-byte (the engine sorts
/// its contributions by confidence too).
fn revision_nway_prelude() -> &'static str {
    concat!(
        "(= (Truth_c2w $c) (/ $c (- 1 $c)))\n",
        "(= (Truth_w2c $w) (/ $w (+ $w 1)))\n",
        "(= (min $a $b) (if (< $a $b) $a $b))\n",
        "(= (max $a $b) (if (> $a $b) $a $b))\n",
        "(= (Truth_Deduction (stv $f1 $c1) (stv $f2 $c2)) (stv (* $f1 $f2) (* (* $f1 $f2) (* $c1 $c2))))\n",
        "(= (Truth_Revision (stv $f1 $c1) (stv $f2 $c2)) (stv (min 1.0 (/ (+ (* (Truth_c2w $c1) $f1) (* (Truth_c2w $c2) $f2)) (+ (Truth_c2w $c1) (Truth_c2w $c2)))) (min 0.99 (max (max (Truth_w2c (+ (Truth_c2w $c1) (Truth_c2w $c2))) $c1) $c2))))\n",
        // Canonical fold: insertion-sort the derivations by confidence, then
        // left-fold Truth_Revision over the sorted list.
        "(= (conf-of (stv $f $c)) $c)\n",
        "(= (ins $x $ys) (if-decons-expr $ys $h $t (if (< (conf-of $x) (conf-of $h)) (cons-atom $x $ys) (cons-atom $h (ins $x $t))) (cons-atom $x ())))\n",
        "(= (isort $xs) (if-decons-expr $xs $h $t (ins $h (isort $t)) ()))\n",
        "(= (revise-fold $xs) (if-decons-expr $xs $h $t (foldl-atom $t $h $acc $x (Truth_Revision $acc $x)) (empty)))\n",
        "(= (rb-deriv $a $c) (match &self (Edge $a $c $t) $t))\n",
        "(= (rb-deriv $a $c) (match &self (Edge $b $c $tbc) (Truth_Deduction (rb $a $b) $tbc)))\n",
        "(= (rb $a $c) (let $ds (collapse (rb-deriv $a $c)) (revise-fold (isort $ds))))\n",
    )
}

/// Z-set revision -- **multi-way disjoint** fan-in: `(Inheritance a z)` is reached
/// by `n` edge-disjoint two-hop paths `a->m_i->z`, each with a distinct
/// confidence, so the statement has `n` (>2) derivations that pool with no
/// evidential overlap. RG-gateable: the recursive `rb` oracle folds the `n`
/// derivations in canonical (confidence-sorted) order, which the routed engine
/// matches byte-for-byte. `expected_count == 1`.
pub fn nal_revision_multiway(n: u64) -> SourceScenario {
    let mut src = String::from(revision_nway_prelude());
    for i in 1..=n {
        // Distinct confidence per path so the canonical sort is unambiguous.
        let c = 0.90 - (i as f64) * 0.01;
        src.push_str(&format!("(Edge a m{i} (stv 1.0 {c}))\n"));
        src.push_str(&format!("(Edge m{i} z (stv 1.0 0.9))\n"));
    }
    src.push_str("!(rb a z)\n");
    SourceScenario {
        id: format!("tax.nal_revision_multiway.n{n}"),
        seed: 0,
        source: src,
        expected_count: Some(1),
        working_dir: None,
    }
}

/// Z-set revision -- **shared evidence**: `n` paths `a->m->p_i->z` all share the
/// first edge `a->m`, so their evidential stamps overlap on `a|m`. Stamps make the
/// engine pool only one (correlated evidence is not independent); the reference,
/// which has no stamps, double-counts `a->m` -> a *wrong* (over-confident) answer.
/// So this is **not** RG-gated; it is validated by hand-computed Rust unit tests.
pub fn nal_revision_shared(n: u64) -> SourceScenario {
    let mut src = String::from(revision_nway_prelude());
    src.push_str("(Edge a m (stv 1.0 0.9))\n");
    for i in 1..=n {
        let c = 0.90 - (i as f64) * 0.01;
        src.push_str(&format!("(Edge m p{i} (stv 1.0 {c}))\n"));
        src.push_str(&format!("(Edge p{i} z (stv 1.0 0.9))\n"));
    }
    src.push_str("!(rb a z)\n");
    SourceScenario {
        id: format!("tax.nal_revision_shared.n{n}"),
        seed: 0,
        source: src,
        expected_count: Some(1),
        working_dir: None,
    }
}

/// Z-set revision -- **cyclic**: a 2-cycle `a<->b` plus edges to `z`. The
/// recursive `rb` oracle does not terminate under the reference (the cycle recurses
/// forever); the stamped engine converges (a self-overlapping re-derivation is not
/// re-pooled). Validated by hand-computed Rust unit tests, not the differential
/// gate. `n` is accepted for a uniform signature (the graph is fixed-size).
pub fn nal_revision_cyclic(_n: u64) -> SourceScenario {
    let mut src = String::from(revision_nway_prelude());
    src.push_str("(Edge a b (stv 1.0 0.9))\n");
    src.push_str("(Edge b a (stv 1.0 0.9))\n");
    src.push_str("(Edge a z (stv 1.0 0.9))\n");
    src.push_str("(Edge b z (stv 1.0 0.8))\n");
    src.push_str("!(rb a z)\n");
    SourceScenario {
        id: "tax.nal_revision_cyclic".to_string(),
        seed: 0,
        source: src,
        expected_count: Some(1),
        working_dir: None,
    }
}

/// Iterative forward-chaining closure -- the Engine C *incremental maintenance*
/// regime (the PLN/DAS assert->derive->assert loop). A base chain of `n` edges
/// `k0->..->kn` is closed to its transitive `reach` fixpoint, then `rounds`
/// stages each append one edge (extending the chain) and re-run `rule-engine`.
///
/// Re-running from scratch re-derives the whole `O((n+r)^2)` closure every round
/// (`O(rounds x n^2)` total); incremental maintenance re-derives only the new
/// node's `O(n+r)` reach pairs (`O(rounds x n)` total), so the gap widens with
/// `n`. The reach-from-`k0` set after all rounds is `{k1..k(n+rounds)}`, so
/// `expected_count == n + rounds`.
pub fn incremental_closure(n: u64, rounds: u64) -> SourceScenario {
    let mut src = String::new();
    src.push_str(concat!(
        "(= (not_exist $pattern) (let $s (mod-space! top) (unify $s $pattern False True)))\n",
        "(= (rule-bool $rule) (case ($rule) ((Empty True) ($_ False))))\n",
        "(= (rule-applicator $rules) (if-decons-expr $rules $head $tail ",
        "(let $res (rule-bool $head) (let $recres (rule-applicator $tail) (cons-atom $res $recres))) ()))\n",
        "(= (applic-checker $outs) (foldl-atom $outs True $a $b (and $a $b)))\n",
        "(= (rule-engine $rules) (if (applic-checker (rule-applicator $rules)) Empty (rule-engine $rules)))\n",
    ));
    src.push_str(concat!(
        "(= (rule1) (match &self (edge $x $y) (if (not_exist (reach $x $y)) (add-atom &self (reach $x $y)) Empty)))\n",
        "(= (rule2) (match &self (, (reach $x $z) (edge $z $y)) (if (not_exist (reach $x $y)) (add-atom &self (reach $x $y)) Empty)))\n",
    ));
    for i in 0..n {
        src.push_str(&format!("(edge k{i} k{})\n", i + 1));
    }
    // Round 0: close the base chain.
    src.push_str("!(rule-engine (rule1 rule2))\n");
    // Each later round appends one edge (a definition committed to the space)
    // then re-derives -- the iterative mutate-then-rederive loop.
    for r in 0..rounds {
        let node = n + r;
        src.push_str(&format!("(edge k{node} k{})\n", node + 1));
        src.push_str("!(rule-engine (rule1 rule2))\n");
    }
    src.push_str(&format!("!(match &self (reach k0 $y) $y)\n"));
    SourceScenario {
        id: format!("tax.incremental_closure.n{n}.r{rounds}"),
        seed: 0,
        source: src,
        expected_count: Some((n + rounds) as usize),
        working_dir: None,
    }
}

/// Demand-driven (backward) reachability -- the exponential-reference Engine C
/// regime. A Fibonacci-path DAG (`edge i->i+1`, `i->i+2`) plus the recursive
/// reflexive-transitive `reach` function, queried as `(unique (reach k0))`.
///
/// The reference evaluates `reach` demand-driven, re-deriving each node once per
/// path (paths grow Fibonacci-fast -> exponential), then `unique` dedups to the
/// set `{k0..kn}`. Under TM-C the auto-router recognizes the idiom and computes
/// the reflexive-transitive closure set-at-a-time in MORK (polynomial). The
/// distinct set is `{k0..kn}`, so `expected_count == n+1`, and the speedup grows
/// super-linearly (the reference is exponential, the routed path polynomial).
pub fn demand_reach(n: u64) -> SourceScenario {
    let mut src = String::new();
    for i in 0..n {
        src.push_str(&format!("(edge k{i} k{})\n", i + 1));
        if i + 2 <= n {
            src.push_str(&format!("(edge k{i} k{})\n", i + 2));
        }
    }
    src.push_str("(= (reach $x) $x)\n");
    src.push_str("(= (reach $x) (match &self (edge $x $y) (reach $y)))\n");
    src.push_str("!(unique (reach k0))\n");
    SourceScenario {
        id: format!("tax.demand_reach.n{n}"),
        seed: 0,
        source: src,
        expected_count: Some((n + 1) as usize),
        working_dir: None,
    }
}

/// General tabling -- a recursive query whose body is a **conjunction** (two
/// patterns), which the hard-coded reachability recognizer rejects but the
/// general tabling engine routes. Reachability over a Fibonacci-path DAG taken
/// in two hops: `(, (edge $x $y) (link $y $z))` with `link` the identity, so the
/// reachable set is still `{k0..kn}` while the body exercises a conjunctive
/// match. Reference recurses per path (exponential); tabling memoizes each
/// subgoal once (polynomial). `expected_count == n+1`.
pub fn tabled_conj(n: u64) -> SourceScenario {
    let mut src = String::new();
    for i in 0..n {
        src.push_str(&format!("(edge k{i} k{})\n", i + 1));
        if i + 2 <= n {
            src.push_str(&format!("(edge k{i} k{})\n", i + 2));
        }
    }
    for i in 0..=n {
        src.push_str(&format!("(link k{i} k{i})\n"));
    }
    src.push_str("(= (reach $x) $x)\n");
    src.push_str("(= (reach $x) (match &self (, (edge $x $y) (link $y $z)) (reach $z)))\n");
    src.push_str("!(unique (reach k0))\n");
    SourceScenario {
        id: format!("tax.tabled_conj.n{n}"),
        seed: 0,
        source: src,
        expected_count: Some((n + 1) as usize),
        working_dir: None,
    }
}

/// General tabling -- two **mutually recursive** predicates over two relations
/// (`rp` steps via `e1` into `rq`, `rq` via `e2` into `rp`). Both relations carry
/// the Fibonacci branching, so the reachable set from `k0` is `{k0..kn}` while the
/// reference enumerates the exponentially-many alternating paths. The tabling
/// engine tables `rp`/`rq` calls separately and resumes to a fixpoint
/// (polynomial). `expected_count == n+1`.
pub fn tabled_mutual(n: u64) -> SourceScenario {
    let mut src = String::new();
    for i in 0..n {
        src.push_str(&format!("(e1 k{i} k{})\n", i + 1));
        if i + 2 <= n {
            src.push_str(&format!("(e1 k{i} k{})\n", i + 2));
        }
        src.push_str(&format!("(e2 k{i} k{})\n", i + 1));
        if i + 2 <= n {
            src.push_str(&format!("(e2 k{i} k{})\n", i + 2));
        }
    }
    src.push_str("(= (rp $x) $x)\n");
    src.push_str("(= (rp $x) (match &self (e1 $x $y) (rq $y)))\n");
    src.push_str("(= (rq $x) $x)\n");
    src.push_str("(= (rq $x) (match &self (e2 $x $y) (rp $y)))\n");
    src.push_str("!(unique (rp k0))\n");
    SourceScenario {
        id: format!("tax.tabled_mutual.n{n}"),
        seed: 0,
        source: src,
        expected_count: Some((n + 1) as usize),
        working_dir: None,
    }
}

/// General tabling -- an **n-ary** recursive predicate: typed reachability
/// `(reachT $x $t)` follows only `(edge $x $y $t)` edges of the queried type `$t`
/// (carried through the recursion), so the tabled call key is a two-tuple. The
/// `red` edges form a Fibonacci-path DAG (the `blu` edges are decoys off the
/// query type), so `(unique (reachT k0 red))` is `{k0..kn}` while the reference
/// enumerates the exponential red-path multiset. `expected_count == n+1`.
pub fn tabled_nary(n: u64) -> SourceScenario {
    let mut src = String::new();
    for i in 0..n {
        src.push_str(&format!("(edge k{i} k{} red)\n", i + 1));
        if i + 2 <= n {
            src.push_str(&format!("(edge k{i} k{} red)\n", i + 2));
        }
        // decoy edges of another type that must NOT be followed.
        src.push_str(&format!("(edge k{i} d{i} blu)\n"));
    }
    src.push_str("(= (reachT $x $t) $x)\n");
    src.push_str("(= (reachT $x $t) (match &self (edge $x $y $t) (reachT $y $t)))\n");
    src.push_str("!(unique (reachT k0 red))\n");
    SourceScenario {
        id: format!("tax.tabled_nary.n{n}"),
        seed: 0,
        source: src,
        expected_count: Some((n + 1) as usize),
        working_dir: None,
    }
}

/// Cross-bang memo (invalidation-aware runtime) -- a heavy *native* (space-
/// independent) computation banged `k` times. The first bang reduces it; the rest
/// are identical bangs, so the cross-bang memo returns the cached result in O(1).
/// Because native reduction never reads the space, these reuse regardless of any
/// mutation. `expected_count == k` (each bang yields `done`).
pub fn memo_repeat_native(work: u64, k: u64) -> SourceScenario {
    let mut src = String::new();
    src.push_str("(= (down $n) (if (== $n 0) done (down (- $n 1))))\n");
    for _ in 0..k {
        src.push_str(&format!("!(down {work})\n"));
    }
    SourceScenario {
        id: format!("tax.memo_repeat_native.w{work}.k{k}"),
        seed: 0,
        source: src,
        expected_count: Some(k as usize),
        working_dir: None,
    }
}

/// Cross-bang memo (invalidation-aware runtime) -- a heavy *space-reading* query
/// (`(unique (reach k0))` over a Fibonacci-path DAG, routed by Engine C tabling)
/// banged `k` times with **no intervening mutation**. The first bang computes the
/// closure; the rest hit the epoch-gated memo (the space epoch is unchanged) and
/// return the cached distinct set in O(1). `expected_count == k * (n + 1)`.
pub fn memo_repeat_query(n: u64, k: u64) -> SourceScenario {
    let mut src = String::new();
    for i in 0..n {
        src.push_str(&format!("(edge k{i} k{})\n", i + 1));
        if i + 2 <= n {
            src.push_str(&format!("(edge k{i} k{})\n", i + 2));
        }
    }
    src.push_str("(= (reach $x) $x)\n");
    src.push_str("(= (reach $x) (match &self (edge $x $y) (reach $y)))\n");
    for _ in 0..k {
        src.push_str("!(unique (reach k0))\n");
    }
    SourceScenario {
        id: format!("tax.memo_repeat_query.n{n}.k{k}"),
        seed: 0,
        source: src,
        expected_count: Some((k * (n + 1)) as usize),
        working_dir: None,
    }
}

/// Per-relation epochs (finer invalidation) -- the iterative assert-A/query-B
/// reasoning loop. The query `(unique (reach k0))` (routed by tabling, read-set =
/// `{edge}`) is repeated `rounds` times, with an **unrelated** `(note rI)` fact
/// asserted between repeats. Under a single global epoch every `note` assert busts
/// the reach memo (recompute each round); under per-relation epochs the reach
/// result survives (it depends only on `edge`), so all repeats after the first are
/// memo hits. `expected_count == rounds * (n + 1)` (each repeat is the distinct
/// reachable set `{k0..kn}`); the `note` asserts are non-bang (no result).
pub fn per_relation_loop(n: u64, rounds: u64) -> SourceScenario {
    let mut src = String::new();
    for i in 0..n {
        src.push_str(&format!("(edge k{i} k{})\n", i + 1));
        if i + 2 <= n {
            src.push_str(&format!("(edge k{i} k{})\n", i + 2));
        }
    }
    src.push_str("(= (reach $x) $x)\n");
    src.push_str("(= (reach $x) (match &self (edge $x $y) (reach $y)))\n");
    for r in 0..rounds {
        if r > 0 {
            // An unrelated mutation between query repeats (does not touch `edge`).
            src.push_str(&format!("(note r{r})\n"));
        }
        src.push_str("!(unique (reach k0))\n");
    }
    SourceScenario {
        id: format!("tax.per_relation_loop.n{n}.r{rounds}"),
        seed: 0,
        source: src,
        expected_count: Some((rounds * (n + 1)) as usize),
        working_dir: None,
    }
}

/// Large load of `n` ground equation facts + one anchored lookup. Load- and
/// codec-dominated; the lookup keeps it a correctness check (exactly 1 result).
pub fn bulk(n: u64) -> SourceScenario {
    let mut src = String::new();
    for i in 0..n {
        src.push_str(&format!("(= (k s{i}) v{i})\n"));
    }
    src.push_str("!(k s0)\n");
    SourceScenario {
        id: format!("tax.bulk.n{n}"),
        seed: 0,
        source: src,
        expected_count: Some(if n > 0 { 1 } else { 0 }),
        working_dir: None,
    }
}

/// Closure-style derivation: `n` base `(edge ..)` facts plus a `step` rule that
/// queries `&self` for an edge, then a lookup that forces repeated matching.
pub fn closure(n: u64) -> SourceScenario {
    let mut src = String::new();
    for i in 0..n {
        src.push_str(&format!("(edge n{i} n{})\n", i + 1));
    }
    src.push_str("(= (succ $x) (match &self (edge $x $y) $y))\n");
    src.push_str("!(succ n0)\n");
    SourceScenario {
        id: format!("tax.closure.n{n}"),
        seed: 0,
        source: src,
        expected_count: Some(1),
        working_dir: None,
    }
}

/// Agent-memory / KB regime: `n` grounded-valued facts `(rec kI I)` -- each
/// carries a grounded integer, so it lands in the always-candidate dynamic class
/// -- plus a self-join probe. Because dynamic atoms cannot be byte-pruned, every
/// probe scans the whole dynamic set; the join issues `n` probes, so a naive
/// `single_query` re-decodes the dynamic class `O(n)` times (the cost the T3
/// dynamic-candidate cache removes). Distinct values keep the result a clean
/// `n` (each fact pairs only with itself) rather than a quadratic blow-up.
pub fn kb(n: u64) -> SourceScenario {
    let mut src = String::new();
    for i in 0..n {
        src.push_str(&format!("(rec k{i} {i})\n"));
    }
    src.push_str("!(match &self (, (rec $a $v) (rec $b $v)) (pair $a $b))\n");
    SourceScenario {
        id: format!("tax.kb.n{n}"),
        seed: 0,
        source: src,
        expected_count: Some(n as usize),
        working_dir: None,
    }
}

// ---------------------------------------------------------------------------
// Chaining workloads (clean-room reimplementations of the GPL-3
// `metta-chaining-examples` benchmarks; see `corpus/realworld/chaining/`).
//
// These add the *proof-term search over a rule/axiom KB* regime the rest of the
// taxonomy lacks (term construction, not relational reachability), parameterized
// by depth / proof-size / theorem-index for scaling curves. They mirror the
// vendored corpus rewrites, so a generator at small scale is the same workload
// the corpus program gates. The native evaluator does not model the named-space
// `match`/`let*`/`superpose`/`collapse` proof search, so TM-C deopts to the
// reference here -- the value is a new correctness-gated workload axis and an
// honest picture of the deopt regime (RG vs TM-C parity, ~1x), not a speedup.
// ---------------------------------------------------------------------------

/// Propositional-calculus rule + axiom bases shared by the metamath generators
/// (ASCII: implication `Imp`, negation `Neg`; modus ponens as a binary rule).
///
/// The axioms/rules are stored as constructor-wrapped facts in the module space
/// `&self` -- `(ax (: NAME PROP))` and `(rule (: NAME TYPE))` -- rather than in
/// `bind!`-created named spaces. `&self` is shared and persisted across bangs by
/// both backends (the reference and the tiered reducer), so the proof search
/// reaches RG-vs-TM-C parity; a `bind!` named space is not carried across the
/// tiered reducer's per-bang model. The constructor wrapper keeps the proof
/// search from matching the program's own `(= ...)` rules / `(: ...)` decls.
const PC_BASES: &str = concat!(
    "(rule (: ax-mp (-> (Imp $a $b) $a $b)))\n",
    "(ax (: ax-1 (Imp $a (Imp $b $a))))\n",
    "(ax (: ax-2 (Imp (Imp $a (Imp $b $c)) (Imp (Imp $a $b) (Imp $a $c)))))\n",
    "(ax (: ax-3 (Imp (Imp (Neg $a) (Neg $b)) (Imp $b $a))))\n",
    "(= (fromNumber $n) (if (<= $n 0) Z (S (fromNumber (- $n 1)))))\n",
);

/// Metamath propositional-calculus **backward** proof search to `depth`: the
/// bounded backward chainer enumerating every theorem/proof reachable by modus
/// ponens within `depth` applications. Scaling knob is the depth.
pub fn pc_backward_chain(depth: u64) -> SourceScenario {
    let mut src = String::from(PC_BASES);
    src.push_str(concat!(
        "(= (bc $depth (: $x $a)) (match &self (ax (: $x $a)) (: $x $a)))\n",
        "(= (bc (S $k) (: ($f $x1 $x2) $b)) (match &self (rule (: $f (-> $a1 $a2 $b))) ",
        "(let* (((: $x1 $a1) (bc $k (: $x1 $a1))) ((: $x2 $a2) (bc $k (: $x2 $a2)))) (: ($f $x1 $x2) $b))))\n",
    ));
    src.push_str(&format!("!(bc (fromNumber {depth}) (: $x $a))\n"));
    SourceScenario {
        id: format!("tax.pc_backward.d{depth}"),
        seed: 0,
        source: src,
        expected_count: None,
        working_dir: None,
    }
}

/// Metamath propositional-calculus **forward** proof generation to `depth`: seed
/// the solution set with the axioms, then apply `depth` waves of modus ponens,
/// folding each wave's conclusions back in. The result set grows fast with depth
/// (the dense, materialization-friendly regime). Scaling knob is the depth.
pub fn pc_forward_chain(depth: u64) -> SourceScenario {
    let mut src = String::from(concat!(
        "(rule (: ax-mp (-> (Imp $a $b) $a $b)))\n",
        "(belief (: ax-1 (Imp $a (Imp $b $a))))\n",
        "(belief (: ax-2 (Imp (Imp $a (Imp $b $c)) (Imp (Imp $a $b) (Imp $a $c)))))\n",
        "(belief (: ax-3 (Imp (Imp (Neg $a) (Neg $b)) (Imp $b $a))))\n",
        "(= (fstep (: $x1 $a1) (: $x2 $a2)) (match &self (rule (: $f (-> $a1 $a2 $b))) (: ($f $x1 $x2) $b)))\n",
        "(= (fwave) (fstep (match &self (belief (: $x1 $a1)) (: $x1 $a1)) (match &self (belief (: $x2 $a2)) (: $x2 $a2))))\n",
        "(= (grow) (let $new (collapse (fwave)) (let $one (superpose $new) (add-atom &self (belief $one)))))\n",
    ));
    for _ in 0..depth {
        src.push_str("!(grow)\n");
    }
    src.push_str("!(match &self (belief $b) $b)\n");
    SourceScenario {
        id: format!("tax.pc_forward.d{depth}"),
        seed: 0,
        source: src,
        expected_count: None,
        working_dir: None,
    }
}

/// The theorems the density sweep cycles through (name, theorem, depth). Index 0
/// is dense (an axiom instance), the last is the absurd query (no proof,
/// density 0). The scaling knob is the *index*, sweeping solution density.
const PC_DENSITY_THEOREMS: &[(&str, &str, u64)] = &[
    ("axiom", "(Imp P (Imp Q P))", 0),
    ("impid", "(Imp (Imp P Q) (Imp P P))", 1),
    ("id", "(Imp P P)", 2),
    ("absurd", "(Neg (Imp P (Imp Q P)))", 2),
];

/// Metamath backward proof search of a specific theorem chosen by `idx` (mod the
/// table), to sweep *solution density* from an axiom instance down to the absurd
/// query. Same bounded backward chainer as [`pc_backward_chain`].
pub fn pc_density(idx: u64) -> SourceScenario {
    let (name, theorem, depth) =
        PC_DENSITY_THEOREMS[(idx as usize) % PC_DENSITY_THEOREMS.len()];
    let mut src = String::from(PC_BASES);
    src.push_str(concat!(
        "(= (bc $depth (: $x $a)) (match &self (ax (: $x $a)) (: $x $a)))\n",
        "(= (bc (S $k) (: ($f $x1 $x2) $b)) (match &self (rule (: $f (-> $a1 $a2 $b))) ",
        "(let* (((: $x1 $a1) (bc $k (: $x1 $a1))) ((: $x2 $a2) (bc $k (: $x2 $a2)))) (: ($f $x1 $x2) $b))))\n",
    ));
    src.push_str(&format!("!(bc (fromNumber {depth}) (: $x {theorem}))\n"));
    SourceScenario {
        id: format!("tax.pc_density.{name}"),
        seed: 0,
        source: src,
        expected_count: None,
        working_dir: None,
    }
}

/// Generic typed (Curry-Howard) synthesis to `depth`: enumerate well-typed
/// programs inhabiting a queried type over a function-composition KB with two
/// combinators. The search space widens with depth. Scaling knob is the depth.
pub fn dtl_synthesize(depth: u64) -> SourceScenario {
    let mut src = String::from(concat!(
        "(kbe (: f (-> Number String)))\n",
        "(kbe (: g (-> String Bool)))\n",
        "(kbe (: h (-> Bool Number)))\n",
        "(kbe (: i (-> String Number Bool)))\n",
        "(kbe (: Comp (-> (-> $b $c) (-> $a $b) (-> $a $c))))\n",
        "(kbe (: Bird (-> (-> $c $d) (-> $a $b $c) (-> $a $b $d))))\n",
        "(= (fromNumber $n) (if (<= $n 0) Z (S (fromNumber (- $n 1)))))\n",
        "(= (synthesize $depth $query) (match &self (kbe $query) $query))\n",
        "(= (synthesize (S $k) $query) (let* (((: $ructor (-> $premise $conclusion)) (match &self (kbe $a) $a)) ",
        "((: ($ructor $proof) $conclusion) $query) ((: $proof $premise) (synthesize $k (: $proof $premise)))) $query))\n",
        "(= (synthesize (S $k) $query) (let* (((: $ructor (-> $premise1 $premise2 $conclusion)) (match &self (kbe $a) $a)) ",
        "((: ($ructor $proof1 $proof2) $conclusion) $query) ((: $proof1 $premise1) (synthesize $k (: $proof1 $premise1))) ",
        "((: $proof2 $premise2) (synthesize $k (: $proof2 $premise2)))) $query))\n",
    ));
    src.push_str(&format!(
        "!(synthesize (fromNumber {depth}) (: $term (-> Number Bool)))\n"
    ));
    SourceScenario {
        id: format!("tax.dtl_synthesize.d{depth}"),
        seed: 0,
        source: src,
        expected_count: None,
        working_dir: None,
    }
}

/// Size-bounded backward proof search (`obc`): enumerate every propositional-
/// calculus proof of size `<= size`. Bounding by proof *size* (not depth) is a
/// finer search-space knob -- the backward-via-forward experiment's core idea.
/// Purely functional (no spaces), so it is robust under both backends.
pub fn bwd_via_fwd(size: u64) -> SourceScenario {
    let src = format!(concat!(
        "(= (obc-gtz $s (: ax-1 (Imp $p (Imp $q $p)))) (MkSized 1 (: ax-1 (Imp $p (Imp $q $p)))))\n",
        "(= (obc-gtz $s (: ax-2 (Imp (Imp $p (Imp $q $r)) (Imp (Imp $p $q) (Imp $p $r))))) ",
        "(MkSized 1 (: ax-2 (Imp (Imp $p (Imp $q $r)) (Imp (Imp $p $q) (Imp $p $r))))))\n",
        "(= (obc-gtz $s (: ax-3 (Imp (Imp (Neg $p) (Neg $q)) (Imp $q $p)))) ",
        "(MkSized 1 (: ax-3 (Imp (Imp (Neg $p) (Neg $q)) (Imp $q $p)))))\n",
        "(= (obc-gtz $s (: (mp $f $x) $b)) (if (< 2 $s) ",
        "(let* (((MkSized $fs (: $f (Imp $a $b))) (obc (- $s 2) (: $f (Imp $a $b)))) ",
        "((MkSized $xs (: $x $a)) (obc (- (- $s 1) $fs) (: $x $a)))) (MkSized (+ (+ $fs $xs) 1) (: (mp $f $x) $b))) (empty)))\n",
        "(= (obc $s (: $x $a)) (if (< 0 $s) (obc-gtz $s (: $x $a)) (empty)))\n",
        "!(obc {size} (: $x $a))\n",
    ), size = size);
    SourceScenario {
        id: format!("tax.bwd_via_fwd.s{size}"),
        seed: 0,
        source: src,
        expected_count: None,
        working_dir: None,
    }
}

/// Build the full taxonomy at the given scales (recursion/arith use the small
/// scale set; relational/bulk/closure/kb use the large one).
pub fn taxonomy(small: &[u64], large: &[u64]) -> Vec<Workload> {
    let mut out = Vec::new();
    for &n in small {
        out.push(Workload { class: "recursion", scale: n, scenario: recursion(n) });
        out.push(Workload { class: "arith", scale: n, scenario: arith(n) });
    }
    for &n in large {
        out.push(Workload { class: "relational", scale: n, scenario: relational(n) });
        out.push(Workload { class: "bulk", scale: n, scenario: bulk(n) });
        out.push(Workload { class: "closure", scale: n, scenario: closure(n) });
    }
    // The dynamic-KB self-join is O(n^2) in `match_atoms` (an unprunable dynamic
    // class joined against itself), so it uses its own modest scales: large
    // enough to show the cache holding the codec/decode cost flat while the
    // match cost is Hyperon-side, small enough to keep the gate tractable.
    for &n in &[64u64, 128, 256] {
        out.push(Workload { class: "kb", scale: n, scenario: kb(n) });
    }
    out
}
