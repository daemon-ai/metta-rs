//! Evaluator parity: every built-in corpus scenario must produce identical
//! normalized results under RG (reference + GroundingSpace) and RM (reference +
//! MorkSpace). This is the phase's evaluator-parity gate for the symbolic +
//! primitive-grounded subset.
//!
//! Phase 10.1 adds the tiered-reducer gate: TM-F and TM-C drive evaluation
//! through the `TieredReducer` (which deopts to the reference interpreter for
//! now), so they must match RM exactly on the reduction corpus.

use metta_rs_harness::{compare, corpus, run, Backend, Scenario};

#[test]
fn corpus_reaches_rg_rm_parity() {
    let mut failures = Vec::new();
    for scenario in corpus::builtin() {
        let rg = run(Backend::ReferenceGrounding, &scenario);
        let rm = run(Backend::ReferenceMork, &scenario);
        let divergences = compare(&rg, &rm);
        if !divergences.is_empty() {
            failures.push(format!("{}: {:?}", scenario.id(), divergences));
        }
    }
    assert!(
        failures.is_empty(),
        "RG vs RM divergences:\n{}",
        failures.join("\n")
    );
}

/// TM-F and TM-C evaluate each `!`-bang via the `TieredReducer` (10.1: always
/// deopts to the reference interpreter). They must therefore match RM exactly.
///
/// Scoped to the built-in reduction corpus: those scenarios are pure
/// reduction (eval/match/joins/grounded values) with no runner-only directives.
/// The per-bang seam (`Metta::evaluate_atom` + direct def loading) does not
/// reproduce `import!`/module fragments or the runner's `max-stack-depth`
/// safeguards, so the full real-MeTTa regression scripts stay on the RG-vs-RM
/// `real_corpus_parity` gate (via `Metta::run`) until the reducer is real (10.2+).
#[test]
fn tiered_reducer_matches_rm() {
    let mut failures = Vec::new();
    for scenario in corpus::builtin() {
        let rm = run(Backend::ReferenceMork, &scenario);
        for tm in [Backend::TieredForcedFallback, Backend::TieredCompiled] {
            let rec = run(tm, &scenario);
            // TM-F always deopts; TM-C also deopts everywhere unless the
            // `reducer` feature compiles a path (Phase 10.2b).
            let expect_all_deopt =
                tm == Backend::TieredForcedFallback || cfg!(not(feature = "reducer"));
            if expect_all_deopt
                && rec.metrics.reducer_steps > 0
                && rec.metrics.deopts != rec.metrics.reducer_steps
            {
                failures.push(format!(
                    "{} [{}]: {} of {} bangs deopted (expected all)",
                    scenario.id(), tm.id(), rec.metrics.deopts, rec.metrics.reducer_steps
                ));
            }
            let divergences = compare(&rm, &rec);
            if !divergences.is_empty() {
                failures.push(format!("{} [{} vs RM]: {:?}", scenario.id(), tm.id(), divergences));
            }
        }
    }
    assert!(
        failures.is_empty(),
        "TM vs RM divergences:\n{}",
        failures.join("\n")
    );
}

/// Phase 10.2b: under the `reducer` feature, `TM-C` actually reduces a chunk of
/// the built-in corpus *in MORK* (deopt < steps), still matches RM, and deopts
/// the cases needing descent under constructors / grounded ops (count, joins).
#[cfg(feature = "reducer")]
#[test]
fn compiled_reduction_exercised() {
    let mut failures = Vec::new();
    let mut total_steps = 0u64;
    let mut total_deopts = 0u64;

    // Phase 10.2c/10.3b: structural recursion that descends under a constructor
    // must reduce *in MORK* via the relational scheme (no deopt). These heads are
    // not defined by the stdlib, so the harness compiles them rather than
    // deopting. 10.3b adds multi-call and nondeterministic descent.
    let descent_ids = [
        "sym.recursion",
        "sym.length",
        "sym.append",
        "sym.map",
        "sym.nondet-descent",
        "sym.cartesian",
        // Phase 10.3c: call-by-value composition reduces in-MORK too.
        "sym.compose",
        "sym.compose-nondet",
        "sym.eval-under-cons",
        "sym.compose-nomatch",
        // Phase 10.4: grounded host-calls (pure) and deferred effects reduce in-MORK.
        "gnd.inc",
        "gnd.sum-list",
        "gnd.cmp",
        "eff.assert",
        "eff.remove",
    ];
    // Phase 10.3a: multiplicity cases must reduce in-MORK and keep both copies.
    let multiplicity_ids = ["sym.diamond", "sym.dup"];

    for scenario in corpus::builtin() {
        let rm = run(Backend::ReferenceMork, &scenario);
        let tmc = run(Backend::TieredCompiled, &scenario);

        let divergences = compare(&rm, &tmc);
        if !divergences.is_empty() {
            failures.push(format!("{} [TM-C vs RM]: {:?}", scenario.id(), divergences));
        }

        if descent_ids.contains(&scenario.id())
            && (tmc.metrics.reducer_steps == 0 || tmc.metrics.deopts != 0)
        {
            failures.push(format!(
                "{} [descent]: expected in-MORK reduction (steps>0, deopt=0), got {}/{}",
                scenario.id(),
                tmc.metrics.deopts,
                tmc.metrics.reducer_steps
            ));
        }

        if multiplicity_ids.contains(&scenario.id()) {
            if tmc.metrics.deopts != 0 || tmc.metrics.reducer_steps == 0 {
                failures.push(format!(
                    "{} [multiplicity]: expected in-MORK reduction (steps>0, deopt=0), got {}/{}",
                    scenario.id(),
                    tmc.metrics.deopts,
                    tmc.metrics.reducer_steps
                ));
            }
            // The point of provenance: the duplicate copy must survive (== RM,
            // which is [A, A]); a set-based store would collapse to one.
            if tmc.outcome.result_count() != 2 {
                failures.push(format!(
                    "{} [multiplicity]: expected 2 results (multiplicity kept), got {}",
                    scenario.id(),
                    tmc.outcome.result_count()
                ));
            }
        }

        total_steps += tmc.metrics.reducer_steps;
        total_deopts += tmc.metrics.deopts;
    }

    assert!(failures.is_empty(), "TM-C vs RM divergences:\n{}", failures.join("\n"));
    assert!(total_steps > 0, "no bangs evaluated via the reducer");
    assert!(
        total_deopts < total_steps,
        "expected some bangs to reduce in-MORK (deopt < steps), got {total_deopts}/{total_steps}"
    );
}
