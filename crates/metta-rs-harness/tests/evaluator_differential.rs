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
            // The reducer path must report a deopt for every bang in 10.1.
            if rec.metrics.reducer_steps > 0 && rec.metrics.deopts != rec.metrics.reducer_steps {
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
