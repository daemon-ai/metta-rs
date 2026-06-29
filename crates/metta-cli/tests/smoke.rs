//! Smoke test: the accelerated tiered runner and the Hyperon reference runner
//! must agree on a sample program's results (the CLI's `metta` vs
//! `metta --reference` invariant), and the file-running path must work.

use std::collections::BTreeMap;

use metta_rs_runner::{MettaRunner, ProgramRun};

const SAMPLE: &str = concat!(
    "!(+ 2 3)\n",
    "(= (count $n) (if (== $n 0) done (count (- $n 1))))\n",
    "!(count 5)\n",
    "(parent tom bob)\n",
    "(parent bob ann)\n",
    "!(match &self (parent $x ann) $x)\n",
);

/// Per-bang sorted multiset of rendered result atoms (order-insensitive within a
/// bang, but bang order preserved).
fn rendered(run: &ProgramRun) -> Vec<Vec<String>> {
    run.groups
        .iter()
        .map(|g| {
            let mut v: Vec<String> = g.iter().map(|a| a.to_string()).collect();
            v.sort();
            v
        })
        .collect()
}

#[test]
fn tiered_and_reference_agree_on_sample() {
    let tiered = MettaRunner::tiered(None).run_source(SAMPLE);
    let reference = MettaRunner::reference(None).run_source(SAMPLE);

    assert!(tiered.error.is_none(), "tiered error: {:?}", tiered.error);
    assert!(reference.error.is_none(), "reference error: {:?}", reference.error);
    assert_eq!(
        rendered(&tiered),
        rendered(&reference),
        "tiered vs reference results diverged\n  tiered={:?}\n  reference={:?}",
        tiered.groups,
        reference.groups
    );
    // The sample has three bangs, all of which produce a result.
    assert_eq!(tiered.groups.len(), 3, "expected 3 bang result groups");
}

#[test]
fn run_file_executes_the_example() {
    // The repo's examples/hello.metta, resolved from the workspace root.
    let root = env!("CARGO_MANIFEST_DIR"); // crates/metta-cli
    let path = std::path::Path::new(root).join("../../examples/hello.metta");
    let run = MettaRunner::tiered(path.parent()).run_file(&path).expect("read example");
    assert!(run.error.is_none(), "example error: {:?}", run.error);
    assert_eq!(run.groups.len(), 3, "hello.metta has three bangs");

    // Spot-check the arithmetic bang.
    let counts: BTreeMap<usize, Vec<String>> = run
        .groups
        .iter()
        .enumerate()
        .map(|(i, g)| (i, g.iter().map(|a| a.to_string()).collect()))
        .collect();
    assert_eq!(counts[&0], vec!["5".to_string()], "(+ 2 3) == 5");
    assert_eq!(counts[&1], vec!["done".to_string()], "(count 5) == done");
}
