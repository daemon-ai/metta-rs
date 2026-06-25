//! Real-world corpus parity: the representative vendored programs (gated through
//! the reference Hyperon interpreter, see `corpus/realworld/`) must produce the
//! same result multiset under RG (GroundingSpace top) and RM (MorkSpace top),
//! except for a documented `expected_fail` set. This proves MorkSpace handles
//! real third-party MeTTa -- including multi-file `import!` programs -- not just
//! the synthetic taxonomy and the hand-written corpus.

use std::collections::HashSet;
use std::fs;

use metta_rs_harness::realworld;
use metta_rs_harness::report::{classify, parse_expected_fail, Classification};
use metta_rs_harness::{compare, run, Backend, Scenario};

fn expected_fail() -> HashSet<String> {
    fs::read_to_string("../../corpus/realworld_expected_fail.txt")
        .or_else(|_| fs::read_to_string("corpus/realworld_expected_fail.txt"))
        .map(|c| parse_expected_fail(&c))
        .unwrap_or_default()
}

#[test]
fn realworld_reaches_rg_rm_parity() {
    let scenarios = realworld::representative();
    if scenarios.is_empty() {
        eprintln!("corpus/realworld not vendored; skipping");
        return;
    }
    let expected_fail = expected_fail();

    let mut regressions = Vec::new();
    let (mut pass, mut xfail) = (0usize, 0usize);
    for scenario in &scenarios {
        let rg = run(Backend::ReferenceGrounding, scenario);
        let rm = run(Backend::ReferenceMork, scenario);
        let divergences = compare(&rg, &rm);
        match classify(scenario.id(), &divergences, &expected_fail) {
            Classification::Pass => pass += 1,
            Classification::Xfail => xfail += 1,
            Classification::Regression => {
                regressions.push(format!("{}: {:?}", scenario.id(), divergences));
            }
        }
    }

    eprintln!(
        "realworld representative: {} programs, {pass} pass, {xfail} xfail, {} regression",
        scenarios.len(),
        regressions.len()
    );
    assert!(
        regressions.is_empty(),
        "unexpected RG vs RM divergences on the real-world corpus:\n{}",
        regressions.join("\n")
    );
}

/// The tiered backend (TM-C) -- whose first tier is the native evaluator with
/// grounded arithmetic + lazy `if` -- must produce the same result multiset as
/// the reference on every representative real-world program. Programs answered
/// natively (e.g. collatz: arithmetic + `if` + recursion) and those that deopt
/// (e.g. relational/stateful) must both match RG. Reports how many ran natively.
#[cfg(feature = "reducer")]
#[test]
fn realworld_tm_c_matches_reference() {
    let scenarios = realworld::representative();
    if scenarios.is_empty() {
        eprintln!("corpus/realworld not vendored; skipping");
        return;
    }
    let expected_fail = expected_fail();

    let mut regressions = Vec::new();
    let mut native = 0usize;
    for scenario in &scenarios {
        let rg = run(Backend::ReferenceGrounding, scenario);
        let tm = run(Backend::TieredCompiled, scenario);
        if tm.metrics.deopts == 0 {
            native += 1;
        }
        let divergences = compare(&rg, &tm);
        if !matches!(
            classify(scenario.id(), &divergences, &expected_fail),
            Classification::Regression
        ) {
            continue;
        }
        regressions.push(format!("{}: {:?}", scenario.id(), divergences));
    }
    eprintln!(
        "realworld TM-C: {} programs, {native} answered with no deopt, {} regression",
        scenarios.len(),
        regressions.len()
    );
    assert!(
        regressions.is_empty(),
        "unexpected RG vs TM-C divergences on the real-world corpus:\n{}",
        regressions.join("\n")
    );
}
