//! Phase 10.4: exactly-once effect boundary.
//!
//! Effectful programs must reach the same final top-module space state under
//! `TM-C` (effects deferred as a `SpaceDelta` and committed atomically only on
//! successful completion) as under `RG` (the reference), with no double or lost
//! effects -- whether `TM-C` reduces in-MORK (commit once) or deopts (discard the
//! uncommitted delta; the reference performs the effect exactly once).
//!
//! Only built with the `reducer` feature (`TM-C` needs the compiled path).
#![cfg(feature = "reducer")]

use metta_rs_harness::{run, Backend, SourceScenario};

/// Assert `RG` and `TM-C` agree on both the result multiset and the final
/// top-module space state (the latter surfaces lost or duplicated effects).
fn assert_effect_parity(id: &str, source: &str) {
    let scenario = SourceScenario::new(id, source);
    let rg = run(Backend::ReferenceGrounding, &scenario);
    let tmc = run(Backend::TieredCompiled, &scenario);
    assert_eq!(rg.outcome.results, tmc.outcome.results, "{id}: result multiset differs");
    assert_eq!(
        rg.outcome.space_atoms, tmc.outcome.space_atoms,
        "{id}: final space differs (lost or double effect)\nRG={:?}\nTM-C={:?}",
        rg.outcome.space_atoms, tmc.outcome.space_atoms
    );
}

#[test]
fn effects_commit_exactly_once() {
    // In-MORK commit: two asserts land exactly once each.
    assert_effect_parity(
        "assert-two",
        "!(add-atom &self (fact A))\n!(add-atom &self (fact B))",
    );

    // In-MORK remove of a loaded def.
    assert_effect_parity(
        "remove-one",
        "(rel x)\n(rel y)\n!(remove-atom &self (rel x))",
    );

    // An in-MORK effect committed by the first bang is visible to a second bang
    // that deopts to the reference (a space query) -- the add happens once.
    assert_effect_parity(
        "assert-then-query",
        "!(add-atom &self (fact A))\n!(match &self (fact $x) $x)",
    );

    // Defer-then-discard: within one bang, an effect is deferred and then a
    // space query forces a deopt. The uncommitted delta is discarded and the
    // reference performs the effect exactly once (not twice).
    assert_effect_parity(
        "defer-then-discard",
        "(= (after $x $y) $y)\n\
         !(after (add-atom &self (fact A)) (match &self (fact A) found))",
    );
}
