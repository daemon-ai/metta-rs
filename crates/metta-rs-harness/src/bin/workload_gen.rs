//! Materialize a generated workload (reproducible by spec + seed).

use std::fs;

use clap::Parser;
use metta_rs_harness::workload::{generate, WorkloadSpec};

#[derive(Parser, Debug)]
#[command(about = "Generate a deterministic MeTTa workload")]
struct Args {
    /// Number of stored equation facts.
    #[arg(long, default_value_t = 1000)]
    atom_count: u64,
    /// Seed (reserved for future randomized distributions).
    #[arg(long, default_value_t = 0)]
    seed: u64,
    /// Output path; prints to stdout if omitted.
    #[arg(long)]
    out: Option<String>,
}

fn main() {
    let args = Args::parse();
    let spec = WorkloadSpec {
        atom_count: args.atom_count,
        seed: args.seed,
    };
    let (source, manifest) = generate(&spec);
    eprintln!(
        "generated n={} expected_count={}",
        manifest.spec.atom_count, manifest.expected_count
    );
    match args.out {
        Some(path) => fs::write(path, source).expect("write workload"),
        None => print!("{source}"),
    }
}
