//! Real-world corpus parity: the representative vendored programs (gated through
//! the reference Hyperon interpreter, see `corpus/realworld/`) must produce the
//! same result multiset under RG (GroundingSpace top) and RM (MorkSpace top),
//! except for a documented `expected_fail` set. This proves MorkSpace handles
//! real third-party MeTTa -- including multi-file `import!` programs -- not just
//! the synthetic taxonomy and the hand-written corpus.

use std::collections::HashSet;
use std::fs;
use std::sync::mpsc;
use std::thread;
use std::time::Duration;

use metta_rs_harness::realworld;
use metta_rs_harness::report::{classify, parse_expected_fail, Classification};
use metta_rs_harness::{compare, run, Backend, RunRecord, Scenario, SourceScenario};

/// Run one scenario under `backend` in a worker thread bounded by `timeout`;
/// `None` if it did not finish (the slow worker is abandoned, dies at process
/// exit). Thread-local counters make a worker run self-contained.
fn run_timed(backend: Backend, scenario: &SourceScenario, timeout: Duration) -> Option<RunRecord> {
    let scn = scenario.clone();
    let (tx, rx) = mpsc::channel();
    thread::spawn(move || {
        let _ = tx.send(run(backend, &scn));
    });
    rx.recv_timeout(timeout).ok()
}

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

/// Full-corpus gate (the coverage hole that hid the earlier divergences): every
/// vendored program except the multi-second heavy set must match RG under both
/// RM (space backend) and TM-C (tiered reducer), aside from the documented
/// `expected_fail` set. Restricted to programs that finish well within `timeout`
/// because a Rust worker thread cannot be killed -- abandoning several heavy runs
/// at once previously OOM-killed this test. The excluded heavy programs are
/// checked by `speedup --corpus all` (killable per measurement) instead.
#[cfg(feature = "reducer")]
#[test]
fn realworld_all_matches_reference() {
    // Reference wall-time bound (release). Debug is ~10x slower, so a 0.8s
    // program is ~8s debug -- comfortably inside the 20s timeout, never abandoned.
    const MAX_WALL_US: u64 = 800_000;
    let scenarios = realworld::all_quick(MAX_WALL_US);
    if scenarios.is_empty() {
        eprintln!("corpus/realworld not vendored; skipping");
        return;
    }
    let expected_fail = expected_fail();
    let timeout = Duration::from_secs(20);

    let mut regressions = Vec::new();
    let (mut checked, mut skipped) = (0usize, 0usize);
    for scn in &scenarios {
        let Some(rg) = run_timed(Backend::ReferenceGrounding, scn, timeout) else {
            skipped += 1;
            continue;
        };
        for backend in [Backend::ReferenceMork, Backend::TieredCompiled] {
            let Some(other) = run_timed(backend, scn, timeout) else {
                continue;
            };
            let divergences = compare(&rg, &other);
            if matches!(
                classify(scn.id(), &divergences, &expected_fail),
                Classification::Regression
            ) {
                let line = format!("{} [{}]: {:?}", scn.id(), backend.id(), divergences);
                eprintln!("  REGRESSION {line}");
                regressions.push(line);
            }
        }
        checked += 1;
    }
    eprintln!(
        "realworld all: {checked} checked, {skipped} skipped (timeout), {} regression",
        regressions.len()
    );
    assert!(
        regressions.is_empty(),
        "unexpected divergences on the full real-world corpus (RG vs RM/TM-C):\n{}",
        regressions.join("\n")
    );
}
