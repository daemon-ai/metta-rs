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

/// Under the `reducer` feature, `TM-C` reduces a chunk of the built-in corpus
/// fine-grained *in MORK* via the native evaluator (Engine A) -- symbolic
/// descent under constructors, nondeterminism, and multiplicity -- with no deopt,
/// while still matching RM. (The fine-grained compiled-MORK reducer that once
/// also served these was retired; the native tier covers them, and the cases it
/// cannot -- e.g. space *effects* -- correctly deopt to the reference.)
#[cfg(feature = "reducer")]
#[test]
fn native_reduction_exercised() {
    let mut failures = Vec::new();
    let mut total_steps = 0u64;
    let mut total_deopts = 0u64;

    // Structural recursion that descends under a constructor (plus nondeterminism
    // and call-by-value composition) reduces fine-grained *in MORK* via the native
    // evaluator (no deopt). These heads are not stdlib-defined, so the harness
    // compiles them natively rather than deopting.
    let descent_ids = [
        "sym.recursion",
        "sym.length",
        "sym.append",
        "sym.map",
        "sym.nondet-descent",
        "sym.cartesian",
        "sym.compose",
        "sym.compose-nondet",
        "sym.eval-under-cons",
        // Note: `sym.compose-nomatch` (a partial/no-match reduction the retired
        // in-MORK pump used to normalize) deopts to the reference under the native
        // tier -- still correct (parity below), just not in-MORK. Synthetic-only.
        // Pure grounded host-calls (arithmetic/comparison) reduce natively too.
        "gnd.inc",
        "gnd.sum-list",
        "gnd.cmp",
    ];
    // Multiplicity cases must reduce in-MORK and keep both copies.
    let multiplicity_ids = ["sym.diamond", "sym.dup"];
    // Space-effect bangs (`add-atom`/`remove-atom`): the native tier is pure, so
    // these correctly deopt to the reference (which commits the effect). The
    // important guarantee is parity (checked below), not that they stay in-MORK.
    let effect_ids = ["eff.assert", "eff.remove"];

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
                "{} [descent]: expected native in-MORK reduction (steps>0, deopt=0), got {}/{}",
                scenario.id(),
                tmc.metrics.deopts,
                tmc.metrics.reducer_steps
            ));
        }

        if multiplicity_ids.contains(&scenario.id()) {
            if tmc.metrics.deopts != 0 || tmc.metrics.reducer_steps == 0 {
                failures.push(format!(
                    "{} [multiplicity]: expected native in-MORK reduction (steps>0, deopt=0), got {}/{}",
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

        // Effect bangs must still produce the correct result (parity, above);
        // they are expected to deopt now that the in-MORK effect path is retired.
        if effect_ids.contains(&scenario.id()) && tmc.metrics.deopts == 0 {
            failures.push(format!(
                "{} [effect]: expected deopt to the reference (pure native tier has no effects)",
                scenario.id()
            ));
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
