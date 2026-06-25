//! T0 tier-policy gate: fine-grained recursion must be kept off the in-MORK
//! reduction path (it is 27-440x slower there, Sec 13.2) while still producing
//! results identical to the reference. The static cost gate pre-empts the
//! in-MORK attempt for deep recursive inputs; correctness is unaffected because
//! the reference oracle still produces the result.

use metta_rs_harness::{compare, run, taxonomy, Backend};

/// A deep recursive input (depth well beyond the gate threshold) must still
/// match the reference exactly under TM-C.
#[test]
fn deep_recursion_matches_reference() {
    let scn = taxonomy::recursion(12);
    let rg = run(Backend::ReferenceGrounding, &scn);
    let tm = run(Backend::TieredCompiled, &scn);
    let div = compare(&rg, &tm);
    assert!(div.is_empty(), "deep recursion TM-C vs RG diverged: {div:?}");
}

/// Under the `reducer` feature, the static cost gate must actually pre-empt the
/// in-MORK attempt for that deep recursion (so the catastrophic pump path is
/// never entered). The counter is read immediately after the run, before any
/// other counter activity on this thread.
#[cfg(feature = "reducer")]
#[test]
fn deep_recursion_is_preempted_by_gate() {
    let scn = taxonomy::recursion(12);
    let _ = run(Backend::TieredCompiled, &scn);
    let snap = metta_rs::counters::snapshot();
    assert!(
        snap.gate_preempts > 0,
        "expected the static cost gate to pre-empt fine-grained recursion, got {}",
        snap.gate_preempts
    );
}

/// Shallow recursion (depth <= gate threshold) is *not* pre-empted -- the
/// in-MORK path is still tried for cheap inputs -- and remains correct.
#[test]
fn shallow_recursion_matches_reference() {
    let scn = taxonomy::recursion(2);
    let rg = run(Backend::ReferenceGrounding, &scn);
    let tm = run(Backend::TieredCompiled, &scn);
    let div = compare(&rg, &tm);
    assert!(div.is_empty(), "shallow recursion TM-C vs RG diverged: {div:?}");
}
