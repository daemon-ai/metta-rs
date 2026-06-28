//! Phase 10.3a: generated differential suite for provenance-tagged multiplicity.
//!
//! Random *terminating* top-level programs must reduce in MORK (`TM-C`) to
//! exactly the same result multiset -- with multiplicity -- as the reference
//! interpreter over a `GroundingSpace` (`RG`, the oracle). Branching and
//! duplicate rules deliberately create nondeterminism and repeated results, so
//! this is the gate that the provenance tagging preserves multiplicity (a
//! set-based store would silently collapse duplicates). Only built with the
//! `reducer` feature (`TM-C` needs the compiled path).
#![cfg(feature = "reducer")]

use metta_rs_harness::{compare, run, Backend, SourceScenario};

/// Tiny deterministic LCG, so the suite is reproducible without a dependency.
struct Lcg(u64);

impl Lcg {
    fn new(seed: u64) -> Self {
        Self(seed ^ 0x9E37_79B9_7F4A_7C15)
    }

    fn next_u64(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        self.0
    }

    /// A value in `0..n` (`n > 0`).
    fn below(&mut self, n: usize) -> usize {
        (self.next_u64() % n as u64) as usize
    }
}

/// Generate a terminating top-level program as MeTTa source.
///
/// Heads `f0..f{k-1}`; each rule RHS is a value (`A`/`B`/`C`) or a call to a
/// strictly-higher head `fj` (`j > i`). Calling only higher heads keeps the
/// rule graph acyclic, so every program terminates. Multiple/duplicate rules
/// per head create nondeterminism and multiplicity. The query is always `(f0)`.
fn generate(rng: &mut Lcg) -> String {
    let values = ["A", "B", "C"];
    let k = 2 + rng.below(3); // 2..=4 heads
    let mut lines = Vec::new();
    for i in 0..k {
        let n_rules = 1 + rng.below(2); // 1..=2 rules per head
        for _ in 0..n_rules {
            // Only a non-last head can call a strictly-higher head.
            let produce_call = i + 1 < k && rng.below(2) == 0;
            let rhs = if produce_call {
                let j = i + 1 + rng.below(k - i - 1);
                format!("(f{j})")
            } else {
                values[rng.below(values.len())].to_string()
            };
            lines.push(format!("(= (f{i}) {rhs})"));
        }
    }
    lines.push("!(f0)".to_string());
    lines.join("\n")
}

#[test]
fn generated_top_level_programs_match_rg() {
    let mut failures = Vec::new();
    let mut any_in_mork = false;

    for seed in 0..200u64 {
        let mut rng = Lcg::new(seed);
        let source = generate(&mut rng);
        let scenario = SourceScenario::new(format!("gen.{seed}"), source.clone());

        let rg = run(Backend::ReferenceGrounding, &scenario);
        let tmc = run(Backend::TieredCompiled, &scenario);

        // These pure top-level programs should compile and run in MORK.
        if tmc.metrics.deopts == 0 && tmc.metrics.reducer_steps > 0 {
            any_in_mork = true;
        }

        let divergences = compare(&rg, &tmc);
        if !divergences.is_empty() {
            failures.push(format!(
                "gen.{seed} (RG={:?} vs TM-C={:?}):\n{source}\n  {divergences:?}",
                rg.outcome.results, tmc.outcome.results
            ));
        }
    }

    assert!(
        failures.is_empty(),
        "TM-C vs RG divergences on generated programs:\n{}",
        failures.join("\n\n")
    );
    assert!(any_in_mork, "expected at least some generated programs to reduce in-MORK");
}

/// Render a `Nat` `(S (S ... Z))` of depth `d`.
fn nat(d: usize) -> String {
    let mut s = String::from("Z");
    for _ in 0..d {
        s = format!("(S {s})");
    }
    s
}

/// Generate a terminating relational (descent) program over `Nat` (Phase 10.3b).
///
/// Heads `f0..f{k-1}`, each with >=1 nondeterministic base rule on `Z` and one
/// recursive rule on `(S $n)` whose calls are always on the predecessor `$n`
/// (every call strictly decreases the `Nat`, so the program terminates).
/// Recursive RHS are often constructor-wrapped (`C`/`P`) to force descent and
/// multi-call joins; overlapping base rules create nondeterminism/multiplicity.
fn generate_relational(rng: &mut Lcg) -> String {
    let values = ["A", "B"];
    let k = 1 + rng.below(2); // 1..=2 heads
    let mut lines = Vec::new();
    for i in 0..k {
        for _ in 0..(1 + rng.below(2)) {
            lines.push(format!("(= (f{i} Z) {})", values[rng.below(values.len())]));
        }
        let a = rng.below(k);
        let b = rng.below(k);
        let rhs = match rng.below(4) {
            0 => values[rng.below(values.len())].to_string(),
            1 => format!("(f{a} $n)"),               // tail call
            2 => format!("(C (f{a} $n))"),           // single call under a constructor
            _ => format!("(P (f{a} $n) (f{b} $n))"), // multi-call under a constructor
        };
        lines.push(format!("(= (f{i} (S $n)) {rhs})"));
    }
    lines.push(format!("!(f0 {})", nat(1 + rng.below(2))));
    lines.join("\n")
}

#[test]
fn generated_relational_programs_match_rg() {
    let mut failures = Vec::new();
    let mut any_in_mork = false;

    for seed in 0..200u64 {
        let mut rng = Lcg::new(seed ^ 0xD1B5_4A32_D192_ED03);
        let source = generate_relational(&mut rng);
        let scenario = SourceScenario::new(format!("genrel.{seed}"), source.clone());

        let rg = run(Backend::ReferenceGrounding, &scenario);
        let tmc = run(Backend::TieredCompiled, &scenario);

        if tmc.metrics.deopts == 0 && tmc.metrics.reducer_steps > 0 {
            any_in_mork = true;
        }

        let divergences = compare(&rg, &tmc);
        if !divergences.is_empty() {
            failures.push(format!(
                "genrel.{seed} (RG={:?} vs TM-C={:?}):\n{source}\n  {divergences:?}",
                rg.outcome.results, tmc.outcome.results
            ));
        }
    }

    assert!(
        failures.is_empty(),
        "TM-C vs RG divergences on generated relational programs:\n{}",
        failures.join("\n\n")
    );
    assert!(any_in_mork, "expected at least some generated relational programs to reduce in-MORK");
}

/// Generate a terminating program with **nested composition** (Phase 10.3c):
/// function calls appear as arguments of other calls, in both rule RHS and the
/// query, so call-by-value argument evaluation is exercised. Heads `f0..f{k-1}`
/// over `Nat`; recursion is always on the predecessor `$n` (terminating). The
/// query nests `f0` applied to another head's call.
fn generate_composed(rng: &mut Lcg) -> String {
    let values = ["A", "B"];
    let k = 2 + rng.below(2); // 2..=3 heads
    let mut lines = Vec::new();
    for i in 0..k {
        for _ in 0..(1 + rng.below(2)) {
            lines.push(format!("(= (f{i} Z) {})", values[rng.below(values.len())]));
        }
        let a = rng.below(k);
        let b = rng.below(k);
        // RHS often nests a call as an argument of a constructor or another call.
        let rhs = match rng.below(4) {
            0 => format!("(C (f{a} $n))"),
            1 => format!("(D (f{a} $n) (f{b} $n))"),
            2 => format!("(f{a} $n)"),
            _ => values[rng.below(values.len())].to_string(),
        };
        lines.push(format!("(= (f{i} (S $n)) {rhs})"));
    }
    // Query nests one call inside another's argument position.
    let depth = 1 + rng.below(2);
    let inner_head = rng.below(k);
    lines.push(format!("!(f0 (f{inner_head} {}))", nat(depth)));
    lines.join("\n")
}

#[test]
fn generated_composed_programs_match_rg() {
    let mut failures = Vec::new();

    for seed in 0..200u64 {
        let mut rng = Lcg::new(seed ^ 0x2545_F491_4F6C_DD1D);
        let source = generate_composed(&mut rng);
        let scenario = SourceScenario::new(format!("gencompose.{seed}"), source.clone());

        let rg = run(Backend::ReferenceGrounding, &scenario);
        let tmc = run(Backend::TieredCompiled, &scenario);

        let divergences = compare(&rg, &tmc);
        if !divergences.is_empty() {
            failures.push(format!(
                "gencompose.{seed} (RG={:?} vs TM-C={:?}):\n{source}\n  {divergences:?}",
                rg.outcome.results, tmc.outcome.results
            ));
        }
    }

    // Correctness (RG parity) is the guarantee. These randomly-composed shapes
    // are not in the native evaluator's fine-grained subset, so they deopt to the
    // reference (the in-MORK fine-grained reducer that used to take some of them
    // was retired -- it had no corpus consumer); parity still holds.
    assert!(
        failures.is_empty(),
        "TM-C vs RG divergences on generated composed programs:\n{}",
        failures.join("\n\n")
    );
}

/// A random arithmetic expression over `+`/`-`/`*` and small integer literals
/// (Phase 10.4): exercises pure grounded host-calls composed by call-by-value.
fn gen_arith(rng: &mut Lcg, depth: usize) -> String {
    if depth == 0 || rng.below(3) == 0 {
        return rng.below(5).to_string();
    }
    let op = ["+", "-", "*"][rng.below(3)];
    format!("({op} {} {})", gen_arith(rng, depth - 1), gen_arith(rng, depth - 1))
}

#[test]
fn generated_arithmetic_matches_rg() {
    let mut failures = Vec::new();
    let mut any_in_mork = false;

    for seed in 0..200u64 {
        let mut rng = Lcg::new(seed ^ 0x94D0_49BB_1331_11EB);
        let source = format!("!{}", gen_arith(&mut rng, 3));
        let scenario = SourceScenario::new(format!("genarith.{seed}"), source.clone());

        let rg = run(Backend::ReferenceGrounding, &scenario);
        let tmc = run(Backend::TieredCompiled, &scenario);

        if tmc.metrics.deopts == 0 && tmc.metrics.reducer_steps > 0 {
            any_in_mork = true;
        }

        let divergences = compare(&rg, &tmc);
        if !divergences.is_empty() {
            failures.push(format!(
                "genarith.{seed} (RG={:?} vs TM-C={:?}):\n{source}\n  {divergences:?}",
                rg.outcome.results, tmc.outcome.results
            ));
        }
    }

    assert!(
        failures.is_empty(),
        "TM-C vs RG divergences on generated arithmetic:\n{}",
        failures.join("\n\n")
    );
    assert!(any_in_mork, "expected some generated arithmetic to reduce in-MORK");
}
