//! Read JSONL run records and report latency + scaling per backend.

use std::collections::BTreeMap;
use std::fs;

use clap::Parser;
use metta_rs_harness::report::fit_scaling_exponent;
use metta_rs_harness::RunRecord;

#[derive(Parser, Debug)]
#[command(about = "Summarize JSONL run records")]
struct Args {
    /// Input JSONL file of run records.
    #[arg(long, name = "in")]
    input: String,
}

fn main() {
    let args = Args::parse();
    let contents = fs::read_to_string(&args.input).expect("read jsonl");

    // backend id -> (n, wall_us) samples, inferred from scaling scenario ids.
    let mut samples: BTreeMap<String, Vec<(f64, f64)>> = BTreeMap::new();
    let mut count = 0usize;
    for line in contents.lines().filter(|l| !l.trim().is_empty()) {
        let record: RunRecord = match serde_json::from_str(line) {
            Ok(r) => r,
            Err(e) => {
                eprintln!("skipping bad record: {e}");
                continue;
            }
        };
        count += 1;
        if let Some(n) = record
            .scenario_id
            .rsplit_once(".n")
            .and_then(|(_, n)| n.parse::<f64>().ok())
        {
            samples
                .entry(record.backend.id().to_string())
                .or_default()
                .push((n, record.metrics.wall_us as f64));
        }
    }

    println!("read {count} records");
    for (backend, s) in &samples {
        match fit_scaling_exponent(s) {
            Some(beta) => println!("  {backend:<6} scaling beta = {beta:.3} ({} points)", s.len()),
            None => println!("  {backend:<6} scaling beta = n/a ({} points)", s.len()),
        }
    }
}
