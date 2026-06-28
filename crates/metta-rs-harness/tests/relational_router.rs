//! Engine C relational auto-router: the forward-chaining `(rule-engine ...)`
//! programs in the corpus (sparql2metta `transitive_closure_clr`/`clr2`) must
//! always match the reference exactly (correctness), and the router must fire the
//! in-MORK set-at-a-time derivation engine on the program whose rules are *clean
//! set-insertion* dedup (`clr`: `not_exist HEAD == add-atom HEAD`).
//!
//! `clr2` is intentionally NOT a target: its `rule1` guard is
//! `(not_exist (Predecessor $x $z))` (free `$z`) while it adds
//! `(Predecessor $x $y)` -- an order-dependent, non-monotone guard the recognizer
//! must reject, so it deopts to the reference (still correct). This proves the
//! recognizer is precise, not just permissive.

#![cfg(feature = "reducer")]

use metta_rs_harness::{compare, realworld, run, Backend, Scenario, SourceScenario};

fn scenario(suffix: &str) -> Option<SourceScenario> {
    realworld::all().into_iter().find(|s| s.id().ends_with(suffix))
}

fn assert_matches_reference(scn: &SourceScenario) -> u64 {
    let rg = run(Backend::ReferenceGrounding, scn);
    let tmc = run(Backend::TieredCompiled, scn);
    let div = compare(&rg, &tmc);
    assert!(
        div.is_empty(),
        "{}: RG vs TM-C divergence: {div:?}\n  RG ={:?}\n  TMC={:?}",
        scn.id(),
        rg.outcome.results,
        tmc.outcome.results
    );
    tmc.metrics.relational_derives
}

#[test]
fn clean_rule_engine_program_uses_engine_c_and_matches() {
    let Some(scn) = scenario("sparql2metta.transitive_closure_clr") else {
        eprintln!("corpus/realworld not vendored; skipping");
        return;
    };
    let derives = assert_matches_reference(&scn);
    assert!(
        derives > 0,
        "clr has clean `not_exist HEAD == add-atom HEAD` rules; the relational \
         engine must fire (relational_derives>0), got {derives}"
    );
}

#[test]
fn order_dependent_rule_engine_program_is_rejected_but_correct() {
    let Some(scn) = scenario("sparql2metta.transitive_closure_clr2") else {
        eprintln!("corpus/realworld not vendored; skipping");
        return;
    };
    // Must still match the reference (deopts), and must NOT be routed (its rule1
    // guard is non-monotone, which the in-MORK set engine cannot reproduce).
    let derives = assert_matches_reference(&scn);
    assert_eq!(
        derives, 0,
        "clr2's non-monotone `not_exist (Predecessor $x $z)` guard must be rejected"
    );
}
