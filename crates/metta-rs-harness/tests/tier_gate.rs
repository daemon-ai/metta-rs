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

/// Deep fine-grained recursion must never hit the catastrophic in-MORK kernel
/// pump. Originally (T0) it was pre-empted by the static gate to the reference;
/// since T4 it is answered by the native fine-grained evaluator (faster, and
/// `deopted == false`). Either way the kernel pump is avoided and the result is
/// correct. This asserts the bang is answered without deopting to the reference.
#[cfg(feature = "reducer")]
#[test]
fn deep_recursion_is_answered_natively() {
    let scn = taxonomy::recursion(12);
    let tm = run(Backend::TieredCompiled, &scn);
    assert!(tm.outcome.error.is_none(), "deep recursion must complete");
    assert_eq!(tm.metrics.deopts, 0, "deep recursion should be answered natively, not deopted");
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
