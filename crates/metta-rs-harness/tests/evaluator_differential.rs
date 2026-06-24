//! Evaluator parity: every built-in corpus scenario must produce identical
//! normalized results under RG (reference + GroundingSpace) and RM (reference +
//! MorkSpace). This is the phase's evaluator-parity gate for the symbolic +
//! primitive-grounded subset.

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
