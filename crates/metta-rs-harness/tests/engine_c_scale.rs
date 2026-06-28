//! Engine C at scale: the scaled forward-chaining benchmark
//! (`taxonomy::forward_chain`) must (a) be answered through the relational
//! auto-router (the `(rule-engine ...)` materialization fires in-MORK), and (b)
//! produce exactly the reference's distinct result set at every scale -- so the
//! in-MORK transitive-closure materialization is correctness-gated as it grows.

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

#[test]
fn forward_chain_materializes_in_mork_and_matches_reference() {
    // Small scales only: the reference `rule-engine` is per-match and the closure
    // is O(n^2), so RG explodes super-linearly (n=8 is already ~10s). Correctness
    // is gated where RG completes; the *win* at larger scale (where RG times out)
    // is measured by `speedup --fc`.
    // 60s (not 30s): the heavy O(n^2)/exponential RG closures can exceed a tight
    // wall under parallel-test CPU contention even though they finish quickly alone.
    let timeout = Duration::from_secs(60);
    for n in [2u64, 4, 8] {
        let scn = taxonomy::forward_chain(n);
        let rg = run_timed(Backend::ReferenceGrounding, &scn, timeout)
            .unwrap_or_else(|| panic!("RG timed out at n={n}"));
        let tmc = run_timed(Backend::TieredCompiled, &scn, timeout)
            .unwrap_or_else(|| panic!("TM-C timed out at n={n}"));

        let div = compare(&rg, &tmc);
        assert!(
            div.is_empty(),
            "n={n}: RG vs TM-C divergence: {div:?}\n  RG ={:?}\n  TMC={:?}",
            rg.outcome.results,
            tmc.outcome.results
        );
        // The reach-from-k0 set is {k1..kn} -- exactly n distinct results.
        assert_eq!(
            rg.outcome.results.len(),
            n as usize,
            "n={n}: expected n distinct reach results"
        );
        // The relational engine must have answered the (rule-engine ...) bang.
        assert!(
            tmc.metrics.relational_derives > 0,
            "n={n}: expected the relational engine to fire (relational_derives>0), got {}",
            tmc.metrics.relational_derives
        );
    }
}

#[test]
fn nal_closure_materializes_in_mork_and_matches_reference() {
    // NAL-1 deductive closure (`<a-->b>,<b-->c> |- <a-->c>`) expressed as a
    // forward-chaining materialization: routed in-MORK under TM-C, per-match under
    // RG. Same O(n^2) closure cost as `forward_chain`, so RG explodes -- keep the
    // correctness gate to small scales where RG completes; the win at larger scale
    // is measured by `speedup --nal`.
    let timeout = Duration::from_secs(60);
    for n in [2u64, 4, 8] {
        let scn = taxonomy::nal_closure(n);
        let rg = run_timed(Backend::ReferenceGrounding, &scn, timeout)
            .unwrap_or_else(|| panic!("RG timed out at n={n}"));
        let tmc = run_timed(Backend::TieredCompiled, &scn, timeout)
            .unwrap_or_else(|| panic!("TM-C timed out at n={n}"));

        let div = compare(&rg, &tmc);
        assert!(
            div.is_empty(),
            "n={n}: RG vs TM-C divergence: {div:?}\n  RG ={:?}\n  TMC={:?}",
            rg.outcome.results,
            tmc.outcome.results
        );
        // The inheritance closure from c0 is {c1..cn} -- exactly n distinct results.
        assert_eq!(
            rg.outcome.results.len(),
            n as usize,
            "n={n}: expected n distinct Inheritance results from c0"
        );
        assert!(
            tmc.metrics.relational_derives > 0,
            "n={n}: expected the relational engine to fire (relational_derives>0), got {}",
            tmc.metrics.relational_derives
        );
    }
}

#[test]
fn incremental_closure_maintains_and_matches_reference() {
    // The iterative assert->derive->assert loop: close a chain, then add edges and
    // re-derive. The router maintains the closure incrementally (reusing the prior
    // closure, deriving only the delta) and dedup-guards the commit, so the result
    // equals the reference's at every round and the incremental path fires.
    // Small scales: the reference re-derives the whole growing closure every round
    // and is slow in a debug build, so keep it where RG completes; the asymptotic
    // curve (RG O(rounds x closure) vs incremental O(rounds x delta)) is measured
    // by the release probe / `speedup`.
    let timeout = Duration::from_secs(60);
    let n = 5u64;
    for rounds in [0u64, 3] {
        let scn = taxonomy::incremental_closure(n, rounds);
        let rg = run_timed(Backend::ReferenceGrounding, &scn, timeout)
            .unwrap_or_else(|| panic!("RG timed out at rounds={rounds}"));
        let tmc = run_timed(Backend::TieredCompiled, &scn, timeout)
            .unwrap_or_else(|| panic!("TM-C timed out at rounds={rounds}"));

        let div = compare(&rg, &tmc);
        assert!(
            div.is_empty(),
            "rounds={rounds}: RG vs TM-C divergence: {div:?}\n  RG ={:?}\n  TMC={:?}",
            rg.outcome.results,
            tmc.outcome.results
        );
        // reach-from-k0 after all rounds is {k1..k(n+rounds)} -- exactly that many.
        assert_eq!(
            rg.outcome.results.len(),
            (n + rounds) as usize,
            "rounds={rounds}: expected n+rounds distinct reachable nodes"
        );
        // Round 0 derives from scratch; each later round is maintained incrementally.
        assert!(
            tmc.metrics.relational_derives > 0,
            "rounds={rounds}: expected the relational engine to fire"
        );
        if rounds > 0 {
            assert!(
                tmc.metrics.relational_incremental > 0,
                "rounds={rounds}: expected incremental maintenance to fire, got {}",
                tmc.metrics.relational_incremental
            );
        }
    }
}

#[test]
fn demand_reach_routes_and_matches_reference() {
    // Demand-driven `(unique (reach k0))` over a Fibonacci-path DAG: the reference
    // re-derives per path (exponential) then dedups; the router computes the
    // reflexive-transitive closure set-at-a-time in MORK. Gated where the
    // reference still completes -- beyond n~13 it panics on TK_MAX_EXPRESSION_SIZE
    // (the collapsed exponential multiset is unrepresentable), which is the point.
    let timeout = Duration::from_secs(60);
    for n in [8u64, 10, 12] {
        let scn = taxonomy::demand_reach(n);
        let rg = run_timed(Backend::ReferenceGrounding, &scn, timeout)
            .unwrap_or_else(|| panic!("RG timed out at n={n}"));
        let tmc = run_timed(Backend::TieredCompiled, &scn, timeout)
            .unwrap_or_else(|| panic!("TM-C timed out at n={n}"));

        let div = compare(&rg, &tmc);
        assert!(
            div.is_empty(),
            "n={n}: RG vs TM-C divergence: {div:?}\n  RG ={:?}\n  TMC={:?}",
            rg.outcome.results,
            tmc.outcome.results
        );
        // The distinct reachable set from k0 is {k0..kn} -- exactly n+1 nodes.
        assert_eq!(
            rg.outcome.results.len(),
            (n + 1) as usize,
            "n={n}: expected n+1 distinct reachable nodes"
        );
        // Reachability is now one case of the general tabling engine.
        assert!(
            tmc.metrics.relational_tabled > 0,
            "n={n}: expected the tabling router to fire, got {}",
            tmc.metrics.relational_tabled
        );
    }
}

#[test]
fn tabled_recursive_queries_route_and_match_reference() {
    // General tabling beyond the hard-coded reachability shape: a conjunctive
    // body, two mutually recursive predicates, and an n-ary (typed) predicate.
    // Each `(unique (PRED ground))` over a Fibonacci-path DAG explodes under RG
    // (per-path recomputation) but is memoized to the distinct set {k0..kn} by the
    // tabling engine -- which must match the reference and actually fire.
    let timeout = Duration::from_secs(30);
    let kinds: [(&str, fn(u64) -> SourceScenario); 3] = [
        ("conj", taxonomy::tabled_conj),
        ("mutual", taxonomy::tabled_mutual),
        ("nary", taxonomy::tabled_nary),
    ];
    for (label, make) in kinds {
        // Small scales only: RG is exponential and these run in parallel with the
        // other heavy parity tests; the larger-scale win is measured by `--tab`.
        for n in [3u64, 5] {
            let scn = make(n);
            let rg = run_timed(Backend::ReferenceGrounding, &scn, timeout)
                .unwrap_or_else(|| panic!("{label} RG timed out at n={n}"));
            let tmc = run_timed(Backend::TieredCompiled, &scn, timeout)
                .unwrap_or_else(|| panic!("{label} TM-C timed out at n={n}"));

            let div = compare(&rg, &tmc);
            assert!(
                div.is_empty(),
                "{label} n={n}: RG vs TM-C divergence: {div:?}\n  RG ={:?}\n  TMC={:?}",
                rg.outcome.results,
                tmc.outcome.results
            );
            assert_eq!(
                rg.outcome.results.len(),
                (n + 1) as usize,
                "{label} n={n}: expected n+1 distinct answers"
            );
            assert!(
                tmc.metrics.relational_tabled > 0,
                "{label} n={n}: expected the tabling router to fire, got {}",
                tmc.metrics.relational_tabled
            );
        }
    }
}

#[test]
fn per_relation_epochs_survive_unrelated_mutation() {
    // The assert-A/query-B loop: a `(unique (reach k0))` query (read-set {edge})
    // repeated `rounds` times, with an unrelated `(note rI)` asserted between
    // repeats. Per-relation epochs let the reach memo survive the note asserts:
    // only the first round computes (tabling), the rest are memo hits. (Under the
    // old global epoch every note assert would bust it -> memo_hits == 0.)
    let timeout = Duration::from_secs(30);
    let rounds = 5u64;
    let n = 8u64;
    let scn = taxonomy::per_relation_loop(n, rounds);
    let rg = run_timed(Backend::ReferenceGrounding, &scn, timeout).expect("RG");
    let tmc = run_timed(Backend::TieredCompiled, &scn, timeout).expect("TM-C");
    let div = compare(&rg, &tmc);
    assert!(div.is_empty(), "per_relation_loop divergence: {div:?}");
    assert_eq!(rg.outcome.results.len(), (rounds * (n + 1)) as usize);
    assert_eq!(
        tmc.metrics.memo_hits,
        rounds - 1,
        "reach query should survive the unrelated note asserts, got {} hits",
        tmc.metrics.memo_hits
    );
    assert_eq!(
        tmc.metrics.relational_tabled, 1,
        "only the first round should compute the closure, got {}",
        tmc.metrics.relational_tabled
    );
}

#[test]
fn per_relation_epoch_invalidates_on_depended_relation() {
    // A mutation to the *depended* relation (`edge`) between identical reach
    // queries must invalidate the memo: the second answer includes the new node
    // (no stale reuse) and matches the reference.
    let timeout = Duration::from_secs(30);
    let src = concat!(
        "(edge k0 k1)\n",
        "(= (reach $x) $x)\n",
        "(= (reach $x) (match &self (edge $x $y) (reach $y)))\n",
        "!(unique (reach k0))\n",
        "(edge k0 knew)\n",
        "!(unique (reach k0))\n",
    );
    let scn = SourceScenario::new("relmemo.inval", src);
    let rg = run_timed(Backend::ReferenceGrounding, &scn, timeout).expect("RG");
    let tmc = run_timed(Backend::TieredCompiled, &scn, timeout).expect("TM-C");
    let div = compare(&rg, &tmc);
    assert!(div.is_empty(), "depended-relation divergence: {div:?}\n RG={:?}\n TMC={:?}", rg.outcome.results, tmc.outcome.results);
    // The edge mutation bumps `edge`'s epoch, so the reach query is recomputed.
    assert_eq!(tmc.metrics.memo_hits, 0, "a mutation to the read relation must invalidate the memo");
}

#[test]
fn closure_cache_survives_unrelated_relation_mutation() {
    // The incremental-maintenance cache uses per-relation epochs too: a rule-engine
    // re-run after an *unrelated* assert takes the fast-path (no re-derivation),
    // and still matches the reference.
    let timeout = Duration::from_secs(30);
    let src = concat!(
        "(edge a b)\n(edge b c)\n",
        "(= (not_exist $p) (let $s (mod-space! top) (unify $s $p False True)))\n",
        "(= (rule-bool $r) (case ($r) ((Empty True) ($_ False))))\n",
        "(= (rule-applicator $rs) (if-decons-expr $rs $h $t (let $res (rule-bool $h) (let $rr (rule-applicator $t) (cons-atom $res $rr))) ()))\n",
        "(= (applic-checker $o) (foldl-atom $o True $a $b (and $a $b)))\n",
        "(= (rule-engine $rs) (if (applic-checker (rule-applicator $rs)) Empty (rule-engine $rs)))\n",
        "(= (rule1) (match &self (edge $x $y) (if (not_exist (reach $x $y)) (add-atom &self (reach $x $y)) Empty)))\n",
        "(= (rule2) (match &self (, (reach $x $z) (edge $z $y)) (if (not_exist (reach $x $y)) (add-atom &self (reach $x $y)) Empty)))\n",
        "!(rule-engine (rule1 rule2))\n",
        "(note n1)\n",
        "!(rule-engine (rule1 rule2))\n",
        "!(match &self (reach a $y) $y)\n",
    );
    let scn = SourceScenario::new("relmemo.closure", src);
    let rg = run_timed(Backend::ReferenceGrounding, &scn, timeout).expect("RG");
    let tmc = run_timed(Backend::TieredCompiled, &scn, timeout).expect("TM-C");
    let div = compare(&rg, &tmc);
    assert!(div.is_empty(), "closure-cache divergence: {div:?}\n RG={:?}\n TMC={:?}", rg.outcome.results, tmc.outcome.results);
    // The second rule-engine run takes the per-relation fast-path despite the note.
    assert!(
        tmc.metrics.relational_incremental >= 1,
        "rule-engine re-run after an unrelated mutation should take the fast-path, got {}",
        tmc.metrics.relational_incremental
    );
}

#[test]
fn cross_bang_memo_reuses_and_matches_reference() {
    // Repeated identical bangs (no mutation between): the cross-bang memo serves
    // k-1 hits and the results still match the reference.
    let timeout = Duration::from_secs(30);
    let k = 3u64;
    for (scn, per) in [
        (taxonomy::memo_repeat_native(50, k), 1usize),
        (taxonomy::memo_repeat_query(6, k), 7usize),
    ] {
        let rg = run_timed(Backend::ReferenceGrounding, &scn, timeout).expect("RG");
        let tmc = run_timed(Backend::TieredCompiled, &scn, timeout).expect("TM-C");
        let div = compare(&rg, &tmc);
        assert!(div.is_empty(), "memo divergence: {div:?}");
        assert_eq!(rg.outcome.results.len(), k as usize * per);
        assert_eq!(
            tmc.metrics.memo_hits,
            k - 1,
            "expected {} memo hits, got {}",
            k - 1,
            tmc.metrics.memo_hits
        );
    }
}

#[test]
fn cross_bang_memo_invalidates_on_mutation() {
    // A space-reading query, then a mutation that changes its answer, then the
    // same query: the epoch bump must force a recompute (no stale memo), so the
    // second answer is the new one and TM-C matches the reference.
    let timeout = Duration::from_secs(30);
    let src = concat!(
        "(edge a b)\n",
        "(= (succ $x) (match &self (edge $x $y) $y))\n",
        "!(succ a)\n",
        "!(add-atom &self (edge a c))\n",
        "!(succ a)\n",
    );
    let scn = SourceScenario::new("memo.inval", src);
    let rg = run_timed(Backend::ReferenceGrounding, &scn, timeout).expect("RG");
    let tmc = run_timed(Backend::TieredCompiled, &scn, timeout).expect("TM-C");
    let div = compare(&rg, &tmc);
    assert!(div.is_empty(), "invalidation divergence: {div:?}\n RG={:?}\n TMC={:?}", rg.outcome.results, tmc.outcome.results);
    // The space-reading query at two different epochs must not be reused.
    assert_eq!(tmc.metrics.memo_hits, 0, "space-reading query must not reuse across a mutation");
}

#[test]
fn cross_bang_memo_native_reuses_across_mutation() {
    // A native (space-independent) bang is reused even across an intervening
    // unrelated mutation -- its result does not depend on the space.
    let timeout = Duration::from_secs(30);
    let src = concat!(
        "(= (down $n) (if (== $n 0) done (down (- $n 1))))\n",
        "!(down 50)\n",
        "!(add-atom &self (foo))\n",
        "!(down 50)\n",
    );
    let scn = SourceScenario::new("memo.native_across_mut", src);
    let rg = run_timed(Backend::ReferenceGrounding, &scn, timeout).expect("RG");
    let tmc = run_timed(Backend::TieredCompiled, &scn, timeout).expect("TM-C");
    let div = compare(&rg, &tmc);
    assert!(div.is_empty(), "native-memo divergence: {div:?}");
    // The second `(down 50)` is a memo hit despite the intervening add-atom.
    assert!(
        tmc.metrics.memo_hits >= 1,
        "native result should reuse across a mutation, got {} hits",
        tmc.metrics.memo_hits
    );
}

#[test]
fn nal_revision_multiway_routes_and_matches_reference() {
    // Multi-way *disjoint* revision: (Inheritance a z) reached by n edge-disjoint
    // paths (>2 derivations). The stamped engine folds them in canonical
    // (ascending-confidence) order; the N-way `rb` oracle folds the same, so
    // TM-C matches RG byte-for-byte (no double-counting needed -- paths disjoint).
    let timeout = Duration::from_secs(30);
    for n in [3u64, 4, 5] {
        let scn = taxonomy::nal_revision_multiway(n);
        let rg = run_timed(Backend::ReferenceGrounding, &scn, timeout)
            .unwrap_or_else(|| panic!("RG timed out at n={n}"));
        let tmc = run_timed(Backend::TieredCompiled, &scn, timeout)
            .unwrap_or_else(|| panic!("TM-C timed out at n={n}"));
        let div = compare(&rg, &tmc);
        assert!(div.is_empty(), "n={n}: RG vs TM-C divergence: {div:?}\n RG={:?}\n TMC={:?}", rg.outcome.results, tmc.outcome.results);
        assert_eq!(rg.outcome.results.len(), 1, "n={n}: one revised belief");
        assert!(tmc.metrics.relational_revised > 0, "n={n}: revising engine should fire (>2 now routes)");
    }
}

/// Confidence of the single `(stv f c)` result of a TM-C run.
fn single_conf(rec: &RunRecord) -> f64 {
    let s = &rec.outcome.results[0];
    // `(stv f c)` -> parse the last whitespace-separated token before the `)`.
    let inner = s.trim_end_matches(')');
    inner.rsplit(' ').next().unwrap().parse().unwrap()
}

#[test]
fn nal_revision_shared_evidence_not_double_counted() {
    // Shared-evidence revision is NOT RG-gated (the reference over-pools the shared
    // edge). Validated under TM-C only: the stamped engine routes and yields a
    // belief well below the over-confident pooled value (the shared `a->m` edge is
    // counted once). The exact stamped value is covered by derive.rs unit tests.
    let timeout = Duration::from_secs(30);
    let scn = taxonomy::nal_revision_shared(3);
    let tmc = run_timed(Backend::TieredCompiled, &scn, timeout).expect("TM-C");
    assert!(tmc.metrics.relational_revised > 0, "shared revision should route");
    assert_eq!(tmc.outcome.results.len(), 1);
    let c = single_conf(&tmc);
    // A single path's confidence is ~0.70; over-pooling all three (the reference)
    // would give ~0.88. The stamped engine must stay near the single-path floor.
    assert!(c < 0.75, "shared-evidence conf {c} should not be over-pooled");
}

#[test]
fn nal_revision_cyclic_converges() {
    // Cyclic revision has no terminating RG oracle (the recursive `rb` loops), so
    // it is TM-C-only: the stamped engine converges (self-overlap is not re-pooled)
    // and returns a bounded belief. Hand-computed exactness is in derive.rs tests.
    let timeout = Duration::from_secs(30);
    let scn = taxonomy::nal_revision_cyclic(0);
    let tmc = run_timed(Backend::TieredCompiled, &scn, timeout)
        .expect("TM-C should converge on the cycle");
    assert!(tmc.metrics.relational_revised > 0, "cyclic revision should route");
    assert_eq!(tmc.outcome.results.len(), 1);
    let c = single_conf(&tmc);
    assert!(c > 0.0 && c <= 0.99, "cyclic conf {c} should be bounded (no inflation)");
}

#[test]
fn nal_revision_routes_and_matches_reference() {
    // In-loop truth revision: a diamond ladder where each statement is reached by
    // two paths whose truths are *revised* (evidence-pooled) and fed into deeper
    // deductions. The reference recurses per path (exponential, re-revising); the
    // router computes the revised-belief least fixpoint directly. The queried
    // belief must match byte-for-byte (pairwise revision is exactly commutative).
    // Only n=2 (the disjoint diamond) is RG-gated. At n>=3 the ladder's two paths
    // share a prefix edge, so the stamped engine correctly under-pools the shared
    // evidence while the over-pooling reference does not -- that faithful
    // divergence is the point of P3, covered by the multiway (disjoint, RG-gated)
    // test plus the shared/cyclic stamped tests and derive.rs unit tests.
    let timeout = Duration::from_secs(30);
    for n in [2u64] {
        let scn = taxonomy::nal_revision(n);
        let rg = run_timed(Backend::ReferenceGrounding, &scn, timeout)
            .unwrap_or_else(|| panic!("RG timed out at n={n}"));
        let tmc = run_timed(Backend::TieredCompiled, &scn, timeout)
            .unwrap_or_else(|| panic!("TM-C timed out at n={n}"));

        let div = compare(&rg, &tmc);
        assert!(
            div.is_empty(),
            "n={n}: RG vs TM-C divergence: {div:?}\n  RG ={:?}\n  TMC={:?}",
            rg.outcome.results,
            tmc.outcome.results
        );
        // The query is one revised belief.
        assert_eq!(rg.outcome.results.len(), 1, "n={n}: expected one revised belief");
        // The in-loop revision engine must have answered the query.
        assert!(
            tmc.metrics.relational_revised > 0,
            "n={n}: expected the revising engine to fire (relational_revised>0), got {}",
            tmc.metrics.relational_revised
        );
    }
}

#[test]
fn nal_closure_tv_materializes_in_mork_and_matches_reference() {
    // Truth-carrying NAL closure: beliefs carry `(stv f c)` computed by
    // `Truth_Deduction` through the closure, answered by best-confidence. The
    // valued auto-router materializes the belief closure; correctness is gated at
    // small scales where RG completes (it explodes super-linearly otherwise).
    let timeout = Duration::from_secs(30);
    for n in [2u64, 4] {
        let scn = taxonomy::nal_closure_tv(n);
        let rg = run_timed(Backend::ReferenceGrounding, &scn, timeout)
            .unwrap_or_else(|| panic!("RG timed out at n={n}"));
        let tmc = run_timed(Backend::TieredCompiled, &scn, timeout)
            .unwrap_or_else(|| panic!("TM-C timed out at n={n}"));

        // The best-confidence query result (and any other bang output) must match.
        let div = compare(&rg, &tmc);
        assert!(
            div.is_empty(),
            "n={n}: RG vs TM-C divergence: {div:?}\n  RG ={:?}\n  TMC={:?}",
            rg.outcome.results,
            tmc.outcome.results
        );
        // best-confidence (Inheritance c0 cn) over a chain is a single belief.
        assert_eq!(
            rg.outcome.results.len(),
            1,
            "n={n}: expected the single best-confidence result"
        );
        assert!(
            tmc.metrics.relational_derives > 0,
            "n={n}: expected the valued relational engine to fire, got {}",
            tmc.metrics.relational_derives
        );
    }
}
