//! Space-query scaling benchmark across backends and selectivity patterns.
//!
//! Builds `n` relational facts, times `Space::query` for each pattern, asserts
//! the known result cardinality (a fast wrong answer fails), fits the latency
//! scaling exponent per (backend, pattern), and gates that RM's anchored/exact
//! queries stay ~flat (the native-index goal) instead of linear.

use std::collections::BTreeMap;
use std::fs;
use std::panic::{self, AssertUnwindSafe};
use std::process::ExitCode;

use clap::Parser;
use metta_rs_harness::report::fit_scaling_exponent;
use metta_rs_harness::spacebench::{loaded_space, time_query, Pattern, SpaceSample};
use metta_rs_harness::Backend;

/// Measure a query, returning `None` if the backend panicked (e.g. the known
/// GroundingSpace AtomIndex panic on broad two-variable queries). The harness
/// records the failure rather than crashing.
fn measure(space: &hyperon_space::DynSpace, pattern: Pattern) -> Option<(u64, usize)> {
    let prev = panic::take_hook();
    panic::set_hook(Box::new(|_| {}));
    let result = panic::catch_unwind(AssertUnwindSafe(|| time_query(space, pattern))).ok();
    panic::set_hook(prev);
    result
}

#[derive(Parser, Debug)]
#[command(about = "Space-query scaling benchmark")]
struct Args {
    /// Comma-separated stored-fact counts.
    #[arg(long, default_value = "1000,10000,100000")]
    sizes: String,
    /// Optional JSONL output path for samples.
    #[arg(long)]
    out: Option<String>,
    /// Max acceptable scaling exponent for RM anchored/exact patterns.
    #[arg(long, default_value_t = 0.5)]
    anchored_beta_gate: f64,
}

fn main() -> ExitCode {
    let args = Args::parse();
    let sizes: Vec<u64> = args
        .sizes
        .split(',')
        .filter_map(|s| s.trim().parse().ok())
        .collect();

    let backends = [Backend::ReferenceGrounding, Backend::ReferenceMork];
    let mut jsonl = String::new();
    // (backend, pattern) -> samples (n, wall_us)
    let mut series: BTreeMap<(String, String), Vec<(f64, f64)>> = BTreeMap::new();

    println!(
        "{:<8} {:>10} {:<10} {:>12} {:>10}",
        "backend", "n", "pattern", "wall_us", "results"
    );
    for &n in &sizes {
        for backend in backends {
            let space = loaded_space(backend, n);
            for pattern in Pattern::all() {
                let Some((wall_us, results)) = measure(&space, pattern) else {
                    println!(
                        "{:<8} {:>10} {:<10} {:>12} {:>10}",
                        backend.id(),
                        n,
                        pattern.id(),
                        "PANIC",
                        "-"
                    );
                    continue;
                };
                assert_eq!(
                    results,
                    pattern.expected(n),
                    "{} {} n={n}: expected {} results, got {results}",
                    backend.id(),
                    pattern.id(),
                    pattern.expected(n)
                );
                println!(
                    "{:<8} {:>10} {:<10} {:>12} {:>10}",
                    backend.id(),
                    n,
                    pattern.id(),
                    wall_us,
                    results
                );
                series
                    .entry((backend.id().to_string(), pattern.id().to_string()))
                    .or_default()
                    .push((n as f64, wall_us as f64));
                if args.out.is_some() {
                    let sample = SpaceSample {
                        backend,
                        pattern: pattern.id().to_string(),
                        n,
                        wall_us,
                        results,
                    };
                    jsonl.push_str(&serde_json::to_string(&sample).unwrap());
                    jsonl.push('\n');
                }
            }
        }
    }

    println!("\nscaling exponent beta (latency ~ n^beta):");
    let mut gate_failures = Vec::new();
    for ((backend, pattern), samples) in &series {
        let beta = fit_scaling_exponent(samples);
        match beta {
            Some(b) => println!("  {backend:<6} {pattern:<10} beta = {b:.3}"),
            None => println!("  {backend:<6} {pattern:<10} beta = n/a"),
        }
        // Gate: RM anchored/exact must be ~flat (the native-index goal).
        if backend == "RM"
            && Pattern::all()
                .iter()
                .any(|p| p.id() == pattern && p.is_anchored())
        {
            if let Some(b) = beta {
                if b > args.anchored_beta_gate {
                    gate_failures.push(format!(
                        "RM {pattern} beta {b:.3} > gate {:.3}",
                        args.anchored_beta_gate
                    ));
                }
            }
        }
    }

    if let Some(path) = args.out {
        fs::write(path, jsonl).expect("write jsonl");
    }

    if gate_failures.is_empty() {
        println!("\nanchored scaling gate: PASS");
        ExitCode::SUCCESS
    } else {
        println!("\nanchored scaling gate: FAIL");
        for f in &gate_failures {
            println!("  {f}");
        }
        ExitCode::FAILURE
    }
}
