//! Space-query scaling + memory benchmark across backends.
//!
//! For each size it reports per-backend memory (bytes-per-atom, peak RSS) and,
//! per selectivity pattern, latency percentiles (p50/p95), result cardinality
//! (asserted against the known value), and prefilter candidate counts. It fits
//! the p50 scaling exponent per (backend, pattern) and gates that RM's
//! anchored/exact queries stay flat. Backend panics (the GroundingSpace AtomIndex
//! issue) are recorded, not fatal.

use std::collections::BTreeMap;
use std::fs;
use std::panic::{self, AssertUnwindSafe};
use std::process::ExitCode;

use clap::Parser;
use metta_rs_harness::report::{fit_scaling_exponent, percentile};
use metta_rs_harness::spacebench::{loaded_space, measure_load, time_query, Pattern};
use metta_rs_harness::Backend;

/// One measured (backend, pattern, n) latency cell.
fn measure(space: &hyperon_space::DynSpace, pattern: Pattern) -> Option<(u64, usize, u64)> {
    let prev = panic::take_hook();
    panic::set_hook(Box::new(|_| {}));
    metta_rs::counters::reset();
    let result = panic::catch_unwind(AssertUnwindSafe(|| time_query(space, pattern))).ok();
    let candidates = metta_rs::counters::snapshot().candidates_visited;
    panic::set_hook(prev);
    result.map(|(us, n)| (us, n, candidates))
}

/// Sample a pattern's latency: a few repeats for cheap queries, one for expensive
/// ones (so a 2 s broad scan does not blow up the run).
fn sample(space: &hyperon_space::DynSpace, pattern: Pattern, repeats: usize) -> Option<(Vec<u64>, usize, u64)> {
    let first = measure(space, pattern)?;
    if first.0 > 50_000 {
        return Some((vec![first.0], first.1, first.2));
    }
    let mut times = vec![first.0];
    let mut results = first.1;
    let mut candidates = first.2;
    for _ in 1..repeats {
        if let Some((us, n, c)) = measure(space, pattern) {
            times.push(us);
            results = n;
            candidates = c;
        }
    }
    Some((times, results, candidates))
}

#[derive(Parser, Debug)]
#[command(about = "Space-query scaling + memory benchmark")]
struct Args {
    /// Comma-separated stored-fact counts.
    #[arg(long, default_value = "10000,100000,1000000")]
    sizes: String,
    /// Latency samples per (cheap) pattern cell.
    #[arg(long, default_value_t = 7)]
    repeats: usize,
    /// Max acceptable p50 scaling exponent for RM anchored/exact patterns.
    #[arg(long, default_value_t = 0.5)]
    anchored_beta_gate: f64,
    /// Optional JSONL output path.
    #[arg(long)]
    out: Option<String>,
}

fn main() -> ExitCode {
    let args = Args::parse();
    let sizes: Vec<u64> = args.sizes.split(',').filter_map(|s| s.trim().parse().ok()).collect();
    let backends = [Backend::ReferenceGrounding, Backend::ReferenceMork];
    let mut jsonl = String::new();
    // (backend, pattern) -> (n, p50) for slope fitting.
    let mut series: BTreeMap<(String, String), Vec<(f64, f64)>> = BTreeMap::new();

    // --- Memory: bytes per atom + peak RSS ---
    println!("== memory ==");
    println!("{:<8} {:>10} {:>14} {:>12}", "backend", "n", "bytes/atom", "peak_rss_kb");
    for &n in &sizes {
        for backend in backends {
            let stats = measure_load(backend, n);
            println!(
                "{:<8} {:>10} {:>14.1} {:>12}",
                backend.id(),
                n,
                stats.bytes_per_atom(),
                stats.peak_rss_kb.map(|k| k.to_string()).unwrap_or_else(|| "-".into()),
            );
            if args.out.is_some() {
                jsonl.push_str(&serde_json::to_string(&stats).unwrap());
                jsonl.push('\n');
            }
        }
    }

    // --- Latency percentiles + candidate counts ---
    println!("\n== latency ==");
    println!(
        "{:<8} {:>10} {:<10} {:>10} {:>10} {:>9} {:>11}",
        "backend", "n", "pattern", "p50_us", "p95_us", "results", "candidates"
    );
    for &n in &sizes {
        for backend in backends {
            let space = loaded_space(backend, n);
            for pattern in Pattern::all() {
                let Some((times, results, candidates)) = sample(&space, pattern, args.repeats) else {
                    println!(
                        "{:<8} {:>10} {:<10} {:>10} {:>10} {:>9} {:>11}",
                        backend.id(), n, pattern.id(), "PANIC", "-", "-", "-"
                    );
                    continue;
                };
                assert_eq!(
                    results,
                    pattern.expected(n),
                    "{} {} n={n}: expected {} results, got {results}",
                    backend.id(), pattern.id(), pattern.expected(n)
                );
                let p50 = percentile(&times, 0.50);
                let p95 = percentile(&times, 0.95);
                println!(
                    "{:<8} {:>10} {:<10} {:>10} {:>10} {:>9} {:>11}",
                    backend.id(), n, pattern.id(), p50, p95, results, candidates
                );
                series
                    .entry((backend.id().to_string(), pattern.id().to_string()))
                    .or_default()
                    .push((n as f64, p50 as f64));
            }
        }
    }

    // --- Scaling exponents + gate ---
    println!("\n== scaling exponent beta (p50 latency ~ n^beta) ==");
    let mut gate_failures = Vec::new();
    for ((backend, pattern), pts) in &series {
        let beta = fit_scaling_exponent(pts);
        match beta {
            Some(b) => println!("  {backend:<6} {pattern:<10} beta = {b:.3}"),
            None => println!("  {backend:<6} {pattern:<10} beta = n/a"),
        }
        let anchored = Pattern::all().iter().any(|p| p.id() == pattern && p.is_anchored());
        if backend == "RM" && anchored {
            if let Some(b) = beta {
                if b > args.anchored_beta_gate {
                    gate_failures.push(format!("RM {pattern} beta {b:.3} > gate {:.3}", args.anchored_beta_gate));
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
