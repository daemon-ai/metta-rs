//! T5 Step 1 - measurement spike (gates the rest of the track).
//!
//! Question: does MORK's set-at-a-time forward-chaining actually *win* on bulk
//! relational derivation, where the demand-driven reference re-derives?
//!
//! Workload: a DAG with edges `i -> i+1` and `i -> i+2`, so the number of paths
//! from the source grows Fibonacci-fast. Single-source reachability:
//!  - Reference (Hyperon, demand-driven): `(reach $x)` recurses over `match
//!    &self (edge $x $y) (reach $y)`, re-deriving `reach(k)` once per path to it
//!    -> exponential work, though the *distinct* reachable set is just {k0..kN}.
//!  - In-MORK: seed `R := edge`, fire the transitive rule
//!    `(, (R $x $z) (R $z $y)) -> (R $x $y)` to a fixpoint (each pass rewrites
//!    every match at once), then read `R(src, *)` -> the same distinct set in
//!    polynomial time.
//!
//! Comparing the *distinct* sets keeps multiplicity clean (a DAG has many paths,
//! but reachability is set-semantics). Correctness is asserted; timings are
//! printed (run with `--release --nocapture`) to inform the go/no-go.

#![cfg(feature = "reducer")]

use std::collections::BTreeSet;
use std::time::Instant;

use hyperon_atom::Atom;
use metta_rs::kernel_adapter::{exec, expr, new_var, symbol, var_ref, KernelSpace};
use metta_rs::kernel_adapter::Budget;
use metta_rs::{codec, GroundedRegistry};
use metta_rs_harness::{run, Backend};

/// The reference MeTTa program: Fibonacci-path DAG + single-source reachability.
fn reference_program(n: u64) -> String {
    let mut s = String::new();
    for i in 0..n {
        s.push_str(&format!("(edge k{i} k{})\n", i + 1));
        if i + 2 <= n {
            s.push_str(&format!("(edge k{i} k{})\n", i + 2));
        }
    }
    s.push_str("(= (reach $x) $x)\n");
    s.push_str("(= (reach $x) (match &self (edge $x $y) (reach $y)))\n");
    s.push_str("!(reach k0)\n");
    s
}

/// In-MORK transitive closure of the same DAG; returns the distinct set reachable
/// from `k0` (reflexively, to match the reference's `(= (reach $x) $x)`).
fn inmork_reachable(n: u64) -> (BTreeSet<String>, std::time::Duration) {
    let r = symbol("R");
    let node = |i: u64| symbol(&format!("k{i}"));

    let mut k = KernelSpace::new();
    for i in 0..n {
        k.insert_encoded(&expr(&[&r, &node(i), &node(i + 1)]));
        if i + 2 <= n {
            k.insert_encoded(&expr(&[&r, &node(i), &node(i + 2)]));
        }
    }

    // (, (R $x $z) (R $z $y)) -> (R $x $y)   [vars: x=0, z=1, y=2]
    let p1 = expr(&[&r, &new_var(), &new_var()]);
    let p2 = expr(&[&r, &var_ref(1), &new_var()]);
    let tpl = expr(&[&r, &var_ref(0), &var_ref(2)]);
    let rule = exec(&symbol("c"), &[&p1, &p2], &[&tpl]);

    let start = Instant::now();
    let mut prev = k.paths().len();
    loop {
        k.insert_encoded(&rule);
        let _ = k.run(&Budget {
            max_steps: 1_000_000,
            max_results: usize::MAX,
            deadline: None,
        });
        let now = k.paths().len();
        if now == prev {
            break;
        }
        prev = now;
    }
    let elapsed = start.elapsed();

    let reg = GroundedRegistry::new();
    let mut set = BTreeSet::new();
    set.insert("k0".to_string()); // reflexive (source reaches itself)
    for path in k.paths() {
        let Ok(Atom::Expression(e)) = codec::decode(&path, &reg) else { continue };
        let cs = e.children();
        if cs.len() == 3 {
            if let (Atom::Symbol(h), Atom::Symbol(x), Atom::Symbol(y)) = (&cs[0], &cs[1], &cs[2]) {
                if h.name() == "R" && x.name() == "k0" {
                    set.insert(y.name().to_string());
                }
            }
        }
    }
    (set, elapsed)
}

/// Distinct reachable set as the reference computes it (dedup its multiset).
fn reference_reachable(n: u64) -> (BTreeSet<String>, std::time::Duration, usize) {
    let program = reference_program(n);
    let scenario = metta_rs_harness::SourceScenario::new(format!("closure.spike.n{n}"), program);
    let start = Instant::now();
    let rec = run(Backend::ReferenceMork, &scenario);
    let elapsed = start.elapsed();
    let multiset_len = rec.metrics.result_count;
    let set: BTreeSet<String> = rec.outcome.results.into_iter().collect();
    (set, elapsed, multiset_len)
}

/// Fast correctness gate (always run): the in-MORK set-at-a-time closure yields
/// exactly the reference's distinct reachable set on small graphs.
#[test]
fn inmork_closure_matches_reference() {
    for n in [8u64, 12, 16] {
        let (mork_set, _) = inmork_reachable(n);
        let (ref_set, _, _) = reference_reachable(n);
        assert_eq!(
            mork_set, ref_set,
            "n{n}: in-MORK closure set must equal the reference reachable set"
        );
    }
}

/// The measured win (ignored by default: the reference is exponential and slow --
/// run with `cargo test --release -- --ignored --nocapture`). Confirms in-MORK
/// beats the demand-driven reference by orders of magnitude with identical sets;
/// this is the T5 go/no-go evidence (observed ~1.6e3x at n=16 to ~3.4e4x at n=24).
#[test]
#[ignore = "slow: exponential reference re-derivation; run with --ignored --nocapture"]
fn inmork_closure_beats_reference() {
    eprintln!("--- closure spike: in-MORK (set-at-a-time) vs reference (demand-driven) ---");
    eprintln!("{:>4}  {:>12}  {:>14}  {:>12}  {:>10}", "n", "mork_us", "ref_us", "ref_multiset", "speedup");
    for n in [16u64, 20, 24] {
        let (mork_set, mork_t) = inmork_reachable(n);
        let (ref_set, ref_t, ref_multiset) = reference_reachable(n);
        assert_eq!(mork_set, ref_set, "n{n}: sets must match");
        let mork_us = mork_t.as_micros();
        let ref_us = ref_t.as_micros();
        let speedup = if mork_us > 0 { ref_us as f64 / mork_us as f64 } else { 0.0 };
        eprintln!("{n:>4}  {mork_us:>12}  {ref_us:>14}  {ref_multiset:>12}  {speedup:>9.1}x");
        assert!(mork_us < ref_us, "n{n}: in-MORK must beat the reference");
    }
}
