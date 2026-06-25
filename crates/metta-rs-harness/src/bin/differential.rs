//! Run the differential corpus across backends and classify divergences.
//!
//! Exits nonzero only on an *unexpected* divergence (a regression); scenarios in
//! the `expected_fail` set are allowed to be red (the standard we have not met).

use std::collections::HashSet;
use std::fs;
use std::process::ExitCode;

use clap::Parser;
use metta_rs_harness::report::{classify, parse_expected_fail, Classification};
use metta_rs_harness::{compare, corpus, realworld, run, Backend, Scenario};

#[derive(Parser, Debug)]
#[command(about = "Differential corpus runner (RG vs RM)")]
struct Args {
    /// Path to the expected-fail list (one scenario id per line).
    #[arg(long, default_value = "corpus/expected_fail.txt")]
    expected_fail: String,
    /// Path to the real-world corpus expected-fail list.
    #[arg(long, default_value = "corpus/realworld_expected_fail.txt")]
    realworld_expected_fail: String,
    /// Optional JSONL output path for run records.
    #[arg(long)]
    out: Option<String>,
}

fn main() -> ExitCode {
    let args = Args::parse();
    let mut expected_fail: HashSet<String> = fs::read_to_string(&args.expected_fail)
        .map(|c| parse_expected_fail(&c))
        .unwrap_or_default();
    if let Ok(c) = fs::read_to_string(&args.realworld_expected_fail) {
        expected_fail.extend(parse_expected_fail(&c));
    }

    let mut jsonl = String::new();
    let mut regressions = 0usize;
    let (mut pass, mut xfail) = (0usize, 0usize);

    let scenarios: Vec<_> = corpus::builtin()
        .into_iter()
        .chain(corpus::regressions(corpus::REGRESSIONS_DIR))
        .chain(realworld::representative())
        .collect();

    for scenario in scenarios {
        let rg = run(Backend::ReferenceGrounding, &scenario);
        let rm = run(Backend::ReferenceMork, &scenario);
        let divergences = compare(&rg, &rm);
        let class = classify(scenario.id(), &divergences, &expected_fail);

        if args.out.is_some() {
            for record in [&rg, &rm] {
                jsonl.push_str(&serde_json::to_string(record).unwrap());
                jsonl.push('\n');
            }
        }

        let tag = match class {
            Classification::Pass => {
                pass += 1;
                "pass"
            }
            Classification::Xfail => {
                xfail += 1;
                "xfail"
            }
            Classification::Regression => {
                regressions += 1;
                "REGRESSION"
            }
        };
        println!("[{tag:>10}] {}", scenario.id());
        if !divergences.is_empty() && class != Classification::Xfail {
            for d in &divergences {
                let summary = format!("{d:?}");
                let truncated: String = summary.chars().take(200).collect();
                println!("             {truncated}");
            }
        }
    }

    if let Some(path) = args.out {
        fs::write(path, jsonl).expect("write jsonl");
    }

    println!("\nRG vs RM: {pass} pass, {xfail} xfail, {regressions} regression");
    if regressions == 0 {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}
