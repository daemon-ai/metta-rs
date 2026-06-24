//! Run a scaling benchmark across backends, emit machine-readable records.
//!
//! Also asserts the generated workload's known result cardinality, so a fast
//! wrong answer is caught, and fits the latency scaling exponent per backend.

use std::fs;

use clap::Parser;
use metta_rs_harness::report::fit_scaling_exponent;
use metta_rs_harness::workload::{scenario, WorkloadSpec};
use metta_rs_harness::{run, Backend};

#[derive(Parser, Debug)]
#[command(about = "Scaling benchmark runner")]
struct Args {
    /// Comma-separated stored-atom counts.
    #[arg(long, default_value = "1000,10000,100000")]
    sizes: String,
    /// Optional JSONL output path for run records.
    #[arg(long)]
    out: Option<String>,
}

fn main() {
    let args = Args::parse();
    let sizes: Vec<u64> = args
        .sizes
        .split(',')
        .filter_map(|s| s.trim().parse().ok())
        .collect();

    let backends = [Backend::ReferenceGrounding, Backend::ReferenceMork];
    let mut jsonl = String::new();
    let mut per_backend: Vec<(Backend, Vec<(f64, f64)>)> =
        backends.iter().map(|b| (*b, Vec::new())).collect();

    println!("{:<8} {:>10} {:>14} {:>8}", "backend", "n", "wall_us", "results");
    for &n in &sizes {
        let spec = WorkloadSpec { atom_count: n, seed: 0 };
        let scn = scenario(&spec);
        let expected = scn.expected_count;
        for (idx, backend) in backends.iter().enumerate() {
            let record = run(*backend, &scn);
            if let Some(exp) = expected {
                assert_eq!(
                    record.metrics.result_count, exp,
                    "{} n={n}: expected {exp} results, got {}",
                    backend.id(),
                    record.metrics.result_count
                );
            }
            println!(
                "{:<8} {:>10} {:>14} {:>8}",
                backend.id(),
                n,
                record.metrics.wall_us,
                record.metrics.result_count
            );
            per_backend[idx]
                .1
                .push((n as f64, record.metrics.wall_us as f64));
            if args.out.is_some() {
                jsonl.push_str(&serde_json::to_string(&record).unwrap());
                jsonl.push('\n');
            }
        }
    }

    println!("\nscaling exponent beta (latency ~ n^beta):");
    for (backend, samples) in &per_backend {
        match fit_scaling_exponent(samples) {
            Some(beta) => println!("  {:<6} beta = {beta:.3}", backend.id()),
            None => println!("  {:<6} beta = n/a", backend.id()),
        }
    }

    if let Some(path) = args.out {
        fs::write(path, jsonl).expect("write jsonl");
    }
}
