//! Real-MeTTa evaluator parity: replay the imported Hyperon regression scripts
//! through full corelib/stdlib under RG (GroundingSpace top) and RM (MorkSpace
//! top), and require RG-vs-RM parity on every script except a documented
//! `expected_fail` set. This is the proof that MorkSpace works for real MeTTa
//! (if/match/let/arithmetic/types/state), not just pure-equation toys.

use std::collections::HashSet;
use std::fs;

use metta_rs_harness::corpus;
use metta_rs_harness::report::{classify, parse_expected_fail, Classification};
use metta_rs_harness::{compare, run, Backend, Scenario};

fn expected_fail() -> HashSet<String> {
    fs::read_to_string("../../corpus/expected_fail.txt")
        .or_else(|_| fs::read_to_string("corpus/expected_fail.txt"))
        .map(|c| parse_expected_fail(&c))
        .unwrap_or_default()
}

fn regressions_dir() -> Option<String> {
    for candidate in ["../../corpus/hyperon_regressions", "corpus/hyperon_regressions"] {
        if std::path::Path::new(candidate).is_dir() {
            return Some(candidate.to_string());
        }
    }
    None
}

#[test]
fn real_corpus_reaches_rg_rm_parity() {
    let Some(dir) = regressions_dir() else {
        eprintln!("corpus/hyperon_regressions not found; skipping");
        return;
    };
    let expected_fail = expected_fail();

    let scenarios = corpus::regressions(&dir);
    assert!(!scenarios.is_empty(), "no regression scripts found in {dir}");

    let mut regressions = Vec::new();
    let (mut pass, mut xfail) = (0usize, 0usize);
    for scenario in scenarios {
        let rg = run(Backend::ReferenceGrounding, &scenario);
        let rm = run(Backend::ReferenceMork, &scenario);
        let divergences = compare(&rg, &rm);
        match classify(scenario.id(), &divergences, &expected_fail) {
            Classification::Pass => pass += 1,
            Classification::Xfail => xfail += 1,
            Classification::Regression => {
                regressions.push(format!("{}: {:?}", scenario.id(), divergences));
            }
        }
    }

    eprintln!("real corpus: {pass} pass, {xfail} xfail, {} regression", regressions.len());
    assert!(
        regressions.is_empty(),
        "unexpected RG vs RM divergences:\n{}",
        regressions.join("\n")
    );
}
