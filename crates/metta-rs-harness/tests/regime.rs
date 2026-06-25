//! T3 regime-win gate: the relational/KB regime is where MORK-backed storage
//! decisively wins. These tests lock in the two durable properties:
//!  1. Robustness + correctness at scale -- MorkSpace (RM) completes relational,
//!     bulk, and dynamic-KB workloads with the correct cardinality at sizes where
//!     GroundingSpace (RG) empirically panics (Phase 11 Sec 13.2). We always
//!     assert RM correctness; when RG happens to complete, it must agree.
//!  2. Near-linear scaling of the native join on MORK.

use metta_rs_harness::report::fit_scaling_exponent;
use metta_rs_harness::taxonomy;
use metta_rs_harness::{run, Backend};

/// RM must complete the relational/bulk/KB regime correctly at a scale where RG
/// is known to struggle; RG is allowed to panic (caught as an error) -- only RM
/// is guaranteed. When RG does complete, the two must agree.
#[test]
fn mork_handles_regime_where_grounding_struggles() {
    let cases = [
        ("relational", taxonomy::relational(1024), 1023usize),
        ("bulk", taxonomy::bulk(1024), 1),
        ("kb", taxonomy::kb(256), 256),
    ];
    for (label, scenario, expected) in cases {
        let rm = run(Backend::ReferenceMork, &scenario);
        assert!(
            rm.outcome.error.is_none(),
            "{label}: RM must complete, got error {:?}",
            rm.outcome.error
        );
        assert_eq!(
            rm.metrics.result_count, expected,
            "{label}: RM result cardinality"
        );

        // RG may panic at this scale (the robustness gap MORK closes); if it
        // completes, its result multiset must match RM's exactly.
        let rg = run(Backend::ReferenceGrounding, &scenario);
        if rg.outcome.error.is_none() {
            assert_eq!(
                rg.outcome.results, rm.outcome.results,
                "{label}: RG completed but diverged from RM"
            );
        }
    }
}

/// The native join on MORK scales ~linearly with KB size (Phase 11 measured the
/// relational class at exponent ~1.0). Guards against a regression to quadratic.
/// `wall_us` carries a fixed per-run setup tax that deflates the small-n points,
/// so the fitted exponent is a conservative upper check.
#[test]
fn relational_join_scales_near_linearly_on_mork() {
    let samples: Vec<(f64, f64)> = [256u64, 512, 1024]
        .into_iter()
        .map(|n| {
            let rec = run(Backend::ReferenceMork, &taxonomy::relational(n));
            assert!(rec.outcome.error.is_none(), "relational n{n} must complete");
            (n as f64, rec.metrics.wall_us as f64)
        })
        .collect();

    let beta = fit_scaling_exponent(&samples).expect("need >= 2 distinct sizes");
    assert!(
        beta < 1.6,
        "relational RM wall should scale ~linearly, got exponent {beta:.2} from {samples:?}"
    );
}

/// The dynamic-KB self-join (every probe scans the dynamic class) stays correct
/// under the memoized dynamic-candidate cache: adding facts then querying must
/// still yield exactly one self-pair per fact.
#[test]
fn dynamic_kb_self_join_is_correct() {
    for n in [16u64, 64, 256] {
        let rm = run(Backend::ReferenceMork, &taxonomy::kb(n));
        assert!(rm.outcome.error.is_none(), "kb n{n} must complete");
        assert_eq!(
            rm.metrics.result_count, n as usize,
            "kb n{n}: one self-pair per fact"
        );
    }
}
