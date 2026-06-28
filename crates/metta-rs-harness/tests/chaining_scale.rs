//! Chaining workloads at scale: the clean-room reimplementations of the GPL-3
//! `metta-chaining-examples` benchmarks (depth/size/density-bounded proof-term
//! search) must produce the *same* result multiset under the reference
//! interpreter (RG) and the tiered reducer (TM-C) at every scale, and actually
//! produce results. This is the proof-term-construction regime (term building
//! over a rule/axiom KB), which the native evaluator does not model, so TM-C
//! deopts to the reference -- but parity must hold, and the workloads must run.
//!
//! Mirrors `tests/engine_c_scale.rs` (worker-thread + timeout to bound any
//! runaway), but asserts parity rather than a specific engine firing.

#![cfg(feature = "reducer")]

use std::sync::mpsc;
use std::thread;
use std::time::Duration;

use metta_rs_harness::{compare, run, taxonomy, Backend, RunRecord, Scenario, SourceScenario};

fn run_timed(b: Backend, scn: &SourceScenario, t: Duration) -> Option<RunRecord> {
    let scn = scn.clone();
    let (tx, rx) = mpsc::channel();
    thread::spawn(move || {
        let _ = tx.send(run(b, &scn));
    });
    rx.recv_timeout(t).ok()
}

/// RG vs TM-C must agree on the result multiset, and (when `expect_nonempty`)
/// the workload must actually produce at least one result. Returns the TM-C
/// record so callers can assert which engine answered.
fn assert_parity(scn: &SourceScenario, expect_nonempty: bool) -> RunRecord {
    let timeout = Duration::from_secs(60);
    let rg = run_timed(Backend::ReferenceGrounding, scn, timeout)
        .unwrap_or_else(|| panic!("{}: RG timed out", scn.id()));
    let tmc = run_timed(Backend::TieredCompiled, scn, timeout)
        .unwrap_or_else(|| panic!("{}: TM-C timed out", scn.id()));
    let div = compare(&rg, &tmc);
    assert!(
        div.is_empty(),
        "{}: RG vs TM-C divergence: {div:?}\n  RG ={:?}\n  TMC={:?}",
        scn.id(),
        rg.outcome.results,
        tmc.outcome.results
    );
    if expect_nonempty {
        assert!(
            !rg.outcome.results.is_empty(),
            "{}: expected at least one result, got none",
            scn.id()
        );
    }
    tmc
}

#[test]
fn pc_backward_chain_matches_reference() {
    for d in [1u64, 2] {
        let tmc = assert_parity(&taxonomy::pc_backward_chain(d), true);
        assert!(
            tmc.metrics.relational_resolved > 0,
            "d={d}: Engine BC backward resolution should answer the (bc ..) bang"
        );
    }
}

#[test]
fn pc_forward_chain_matches_reference() {
    for d in [1u64, 2] {
        assert_parity(&taxonomy::pc_forward_chain(d), true);
    }
}

#[test]
fn pc_density_sweep_matches_reference() {
    // idx 0..3: axiom instance, impid, id (all provable -> nonempty) and the
    // absurd query (idx 3, no proof -> empty); parity must hold for all.
    for i in 0u64..4 {
        let expect_nonempty = i != 3;
        let tmc = assert_parity(&taxonomy::pc_density(i), expect_nonempty);
        assert!(
            tmc.metrics.relational_resolved > 0,
            "idx={i}: Engine BC should answer the density-sweep (bc ..) bang"
        );
    }
}

#[test]
fn dtl_synthesize_matches_reference() {
    // depth 0 has no inhabitant of (-> Number Bool) (it needs one composition),
    // so it is correctly empty; depth 1 yields (Comp g f). Parity holds for both.
    for d in [0u64, 1] {
        let tmc = assert_parity(&taxonomy::dtl_synthesize(d), d >= 1);
        assert!(
            tmc.metrics.relational_resolved > 0,
            "d={d}: Engine BC should answer the (synthesize ..) bang"
        );
    }
}

#[test]
fn bwd_via_fwd_matches_reference() {
    // Size-bounded backward proof search (purely functional, no spaces).
    for s in [1u64, 3, 5] {
        assert_parity(&taxonomy::bwd_via_fwd(s), true);
    }
}

fn inline(id: &str, source: &str) -> SourceScenario {
    SourceScenario {
        id: id.to_string(),
        seed: 0,
        source: source.to_string(),
        expected_count: None,
        working_dir: None,
    }
}

/// An `assertEqual`-wrapped backward call: the bang head is `assertEqual`, so the
/// top-level recognizer cannot fire -- the unified grounded-operation layer
/// registers the backward predicate so the reference interpreter calls Engine BC
/// for the *nested* `(synthesize ..)`, accelerating it at RG parity.
#[test]
fn assertequal_wrapped_backward_routes_via_grounded_op() {
    let src = concat!(
        "(= (fromNumber $n) (if (<= $n 0) Z (S (fromNumber (- $n 1)))))\n",
        "(kbe (: f (-> Number String)))\n",
        "(kbe (: g (-> String Bool)))\n",
        "(kbe (: Comp (-> (-> $b $c) (-> $a $b) (-> $a $c))))\n",
        "(= (synthesize $depth $query) (match &self (kbe $query) $query))\n",
        "(= (synthesize (S $k) $query)\n",
        "   (let* (((: $ructor (-> $premise $conclusion)) (match &self (kbe $a) $a))\n",
        "          ((: ($ructor $proof) $conclusion) $query)\n",
        "          ((: $proof $premise) (synthesize $k (: $proof $premise))))\n",
        "     $query))\n",
        "!(assertEqual (synthesize (fromNumber 1) (: $p (-> Number Bool)))\n",
        "              (: (Comp g f) (-> Number Bool)))\n",
    );
    let tmc = assert_parity(&inline("chaining.wrapped.inline", src), true);
    assert!(
        tmc.metrics.relational_resolved > 0,
        "grounded BackwardOp should accelerate the assertEqual-nested (synthesize ..)"
    );
}

/// A backward rule whose premise is a *conjunctive* `(match &self (, p1 p2) ..)`
/// must route through Engine BC (left-to-right binding-threaded conjuncts) at RG
/// parity. This is the natural shape of an n-ary inference rule (the conjunct
/// bindings flow: `$p` bound by the first conjunct constrains the second).
#[test]
fn conjunctive_match_routes_at_parity() {
    let src = concat!(
        "(= (fromNumber $n) (if (<= $n 0) Z (S (fromNumber (- $n 1)))))\n",
        "(parent tom bob)\n",
        "(parent bob ann)\n",
        "(parent bob sam)\n",
        "(parent kim tom)\n",
        "(= (gp $d (grandchildren-of $g))\n",
        "   (match &self (, (parent $g $p) (parent $p $c)) (gc $g $p $c)))\n",
        "!(gp (fromNumber 1) (grandchildren-of tom))\n",
    );
    let tmc = assert_parity(&inline("chaining.conjunctive.inline", src), true);
    assert!(
        tmc.metrics.relational_resolved > 0,
        "conjunctive-premise backward rule should route through Engine BC"
    );
}

/// Stage 4 (broadened recognizer): the curried-application and nested-proof-term
/// backward shapes (`dtl/curried`, `proof_tree`) route through Engine BC at RG
/// parity when invoked as a bare `(bc ..)` bang. (In the corpus these `bc` calls
/// sit inside `assertEqual`, so the bang head is `assertEqual` and they deopt;
/// the recognizer handles the underlying clause shape itself, validated here.)
#[test]
fn curried_application_shape_routes_at_parity() {
    let src = concat!(
        "(= (fromNumber $n) (if (<= $n 0) Z (S (fromNumber (- $n 1)))))\n",
        "(kbe (: ax_a A))\n",
        "(kbe (: ax_ab (Imp A B)))\n",
        "(kbe (: ax_bc (Imp B C)))\n",
        "(kbe (: ModusPonens (-> (Imp $p $q) (-> $p $q))))\n",
        "(= (bc (: $prf $ccln) $_) (match &self (kbe (: $prf $ccln)) (: $prf $ccln)))\n",
        "(= (bc (: ($prfabs $prfarg) $ccln) (S $k))\n",
        "   (let* (((: $prfabs (-> $prms $ccln)) (bc (: $prfabs (-> $prms $ccln)) $k))\n",
        "          ((: $prfarg $prms) (bc (: $prfarg $prms) $k)))\n",
        "     (: ($prfabs $prfarg) $ccln)))\n",
        "!(bc (: $prf C) (fromNumber 3))\n",
    );
    let tmc = assert_parity(&inline("chaining.curried.inline", src), true);
    assert!(
        tmc.metrics.relational_resolved > 0,
        "curried-application backward shape should route through Engine BC"
    );
}

#[test]
fn proof_tree_shape_routes_at_parity() {
    let src = concat!(
        "(= (fromNumber $n) (if (<= $n 0) Z (S (fromNumber (- $n 1)))))\n",
        "(kbe (: pa A))\n",
        "(kbe (: pab (Imp A B)))\n",
        "(kbe (: pbc (Imp B C)))\n",
        "(kbe (: ModusPonens (-> (Imp $p $q) (-> $p $q))))\n",
        "(= (bc $_ (: $prf $ccln)) (match &self (kbe (: $prf $ccln)) (: $prf $ccln)))\n",
        "(= (bc (S $k) (: ($prfabs (: $prfarg $prms)) $ccln))\n",
        "   (let* (((: $prfabs (-> $prms $ccln)) (bc $k (: $prfabs (-> $prms $ccln))))\n",
        "          ((: $prfarg $prms) (bc $k (: $prfarg $prms))))\n",
        "     (: ($prfabs (: $prfarg $prms)) $ccln)))\n",
        "!(bc (fromNumber 3) (: $prf C))\n",
    );
    let tmc = assert_parity(&inline("chaining.proof_tree.inline", src), true);
    assert!(
        tmc.metrics.relational_resolved > 0,
        "nested proof-term backward shape should route through Engine BC"
    );
}

/// Phase 2 (grounded combinator eval): probabilistic backward chaining -- a
/// `let*` binding `($pbl (* $pa $pg))` combining probabilities via a grounded op
/// -- routes through Engine BC at RG parity (the grounded value is reduced via the
/// reference, so it matches `Metta::run`).
#[test]
fn probabilistic_backward_chaining_routes_at_parity() {
    let src = concat!(
        "(= (fromNumber $n) (if (<= $n 0) Z (S (fromNumber (- $n 1)))))\n",
        "(kbe (: 0.8 sa (stress ann)))\n",
        "(kbe (: 0.6 iab (influences ann bob)))\n",
        "(kbe (: 0.5 iah (influences ann henry)))\n",
        "(kbe (: 1 ss (-> (stress $x) (smokes $x))))\n",
        "(kbe (: 1 iss (-> (influences $y $x) (smokes $y) (smokes $x))))\n",
        "(= (pbc $_ (: $pbl $prf $ccln)) (match &self (kbe (: $pbl $prf $ccln)) (: $pbl $prf $ccln)))\n",
        "(= (pbc (S $k) (: $pbl ($prfabs $prfarg) $ccln))\n",
        "   (let* (((: $pa $prfabs (-> $prms $ccln)) (pbc $k (: $pa $prfabs (-> $prms $ccln))))\n",
        "          ((: $pg $prfarg $prms) (pbc $k (: $pg $prfarg $prms)))\n",
        "          ($pbl (* $pa $pg)))\n",
        "     (: $pbl ($prfabs $prfarg) $ccln)))\n",
        "(= (pbc (S $k) (: $pbl ($prfabs $prfarg1 $prfarg2) $ccln))\n",
        "   (let* (((: $pa $prfabs (-> $prms1 $prms2 $ccln)) (pbc $k (: $pa $prfabs (-> $prms1 $prms2 $ccln))))\n",
        "          ((: $p1 $prfarg1 $prms1) (pbc $k (: $p1 $prfarg1 $prms1)))\n",
        "          ((: $p2 $prfarg2 $prms2) (pbc $k (: $p2 $prfarg2 $prms2)))\n",
        "          ($pbl (* $pa (* $p1 $p2))))\n",
        "     (: $pbl ($prfabs $prfarg1 $prfarg2) $ccln)))\n",
        "!(pbc (fromNumber 2) (: $pbl $prf (smokes ann)))\n",
    );
    let tmc = assert_parity(&inline("chaining.prob.routes.inline", src), true);
    assert!(
        tmc.metrics.relational_resolved > 0,
        "probabilistic backward chaining (grounded `(* ..)` combine) should route"
    );
}

/// Gated deopt: a control-hook (`if`/`case`) in a backward step rule is outside
/// the engine's fragment, so the recognizer declines it and it deopts to the
/// reference -- parity must still hold, with the BC engine *not* firing.
#[test]
fn control_hook_shape_deopts_at_parity() {
    let src = concat!(
        "(= (fromNumber $n) (if (<= $n 0) Z (S (fromNumber (- $n 1)))))\n",
        "(kbe (: a A))\n",
        "(= (g $_ (: $p $t)) (match &self (kbe (: $p $t)) (: $p $t)))\n",
        "(= (g (S $k) (: $p $t)) (if (== $t A) (g $k (: $p $t)) (: stop $t)))\n",
        "!(g (fromNumber 1) (: $p A))\n",
    );
    let tmc = assert_parity(&inline("chaining.control.inline", src), true);
    assert_eq!(
        tmc.metrics.relational_resolved, 0,
        "a control-hook (`if`) backward rule is outside the fragment and must deopt"
    );
}

/// General predicate tabling (§14.20): a size-bounded proof-search predicate
/// (`obc`, mutual recursion + `if`/arithmetic + a tree-recursive `mp` rule with
/// two sub-proof calls) is outside Engine BC's fragment (the `if` control hook),
/// so it is *tabled* -- a memoizing grounded op delegating clause bodies to the
/// interpreter. Parity must hold and the tabling route must fire.
#[test]
fn tree_recursive_proof_search_routes_via_tabling() {
    let src = concat!(
        "(= (obc-gtz $s (: ax1 A)) (MkSized 1 (: ax1 A)))\n",
        "(= (obc-gtz $s (: ax2 (Imp A B))) (MkSized 1 (: ax2 (Imp A B))))\n",
        "(= (obc-gtz $s (: (mp $f $x) $b))\n",
        "   (if (< 2 $s)\n",
        "       (let* (((MkSized $fs (: $f (Imp $a $b))) (obc (- $s 2) (: $f (Imp $a $b))))\n",
        "              ((MkSized $xs (: $x $a)) (obc (- (- $s 1) $fs) (: $x $a))))\n",
        "         (MkSized (+ (+ $fs $xs) 1) (: (mp $f $x) $b)))\n",
        "       (empty)))\n",
        "(= (obc $s (: $x $a)) (if (< 0 $s) (obc-gtz $s (: $x $a)) (empty)))\n",
        "!(obc 3 (: $x $a))\n",
    );
    let tmc = assert_parity(&inline("chaining.tabled.obc.inline", src), true);
    assert!(
        tmc.metrics.predicate_tabled > 0,
        "tree-recursive proof search (>=2 recursive calls, non-accumulating) should table"
    );
    assert_eq!(
        tmc.metrics.relational_resolved, 0,
        "an `if`/arithmetic proof-search predicate is outside Engine BC -- it tables instead"
    );
}

/// Selectivity (§14.20): a *linear* read-only recursive predicate (one recursive
/// call per body -- no overlapping-subproblem sharing) must NOT be tabled (it
/// would only add per-call interpret overhead and deep re-entrant stack
/// pressure). Parity must hold via whichever tier handles it; tabling must not
/// fire. (Accumulating tree recursion -- the non-ground-unsound case -- is
/// excluded too; validated by `chaining.lambda_abstraction` in the corpus gate.)
#[test]
fn linear_recursion_not_tabled() {
    let src = concat!(
        "(= (len Nil) 0)\n",
        "(= (len (Cons $h $t)) (+ 1 (len $t)))\n",
        "!(len (Cons a (Cons b (Cons c Nil))))\n",
    );
    let tmc = assert_parity(&inline("chaining.linear.inline", src), true);
    assert_eq!(
        tmc.metrics.predicate_tabled, 0,
        "linear recursion (<=1 recursive call per body) must not be tabled"
    );
}
