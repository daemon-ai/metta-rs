//! Space-query scaling + memory benchmark across backends.
//!
//! Three reports: a memory matrix (bytes-per-atom across atom shapes, optionally
//! with isolated per-backend peak RSS via subprocess-per-cell), a coarse RM
//! memory breakdown (stored path bytes vs trie/other overhead), and a latency
//! matrix (p50/p95 per selectivity pattern with a flat-scaling gate). Backend
//! panics (the GroundingSpace AtomIndex issue) are recorded, not fatal.

use std::collections::BTreeMap;
use std::env;
use std::panic::{self, AssertUnwindSafe};
use std::process::{Command, ExitCode};
use std::time::Instant;

use clap::Parser;
use metta_rs::MorkSpace;
use metta_rs_harness::report::{fit_scaling_exponent, percentile};
use metta_rs_harness::spacebench::{
    encoded_path_bytes, join_chain_grounding, join_chain_mork, join_chain_query, loaded_space,
    measure_load_shaped, mork_loaded, time_join_grounding, time_join_native, time_join_unordered,
    time_mork_match, time_query, LoadStats, MatchMode, Pattern, Shape,
};
use metta_rs_harness::Backend;
use serde::{Deserialize, Serialize};

#[derive(Parser, Debug)]
#[command(about = "Space-query scaling + memory benchmark")]
struct Args {
    /// Comma-separated stored-fact counts.
    #[arg(long, default_value = "10000,100000,1000000")]
    sizes: String,
    /// Drop sizes above this cap (guard for the opt-in 10^7 run).
    #[arg(long, default_value_t = 1_000_000)]
    max_size: u64,
    /// The reference (`GroundingSpace`) is built/measured only at sizes <= this.
    /// Above it the matrices are **MORK-only** (`MorkStore`/`MorkSpace`): this is
    /// MORK/PathMap scaling validation, NOT a reference comparison -- the
    /// reference OOMs/dies well before the large band, so it is excluded (not
    /// merely panic-caught). Raise alongside `--max-size` for a larger RG band.
    #[arg(long, default_value_t = 1_000_000)]
    reference_max_size: u64,
    /// Measure each memory cell in its own subprocess for clean peak RSS.
    #[arg(long, default_value_t = false)]
    isolate: bool,
    /// Latency samples per (cheap) pattern cell.
    #[arg(long, default_value_t = 7)]
    repeats: usize,
    /// Max acceptable p50 scaling exponent for RM anchored/exact patterns.
    #[arg(long, default_value_t = 0.5)]
    anchored_beta_gate: f64,
    /// Internal: measure a single `backend,n,shape` cell and print one JSON line.
    #[arg(long)]
    measure_cell: Option<String>,
    /// Run the RM native-vs-match_atoms matching microbench.
    #[arg(long, default_value_t = true)]
    match_bench: bool,
    /// Samples per match-bench cell.
    #[arg(long, default_value_t = 5)]
    match_repeats: usize,
    /// Run the 2/3/5-way join microbench (RG vs RM-native vs RM-unordered).
    #[arg(long, default_value_t = true)]
    join_bench: bool,
    /// Comma-separated join degrees (factor counts).
    #[arg(long, default_value = "2,3,5")]
    join_degrees: String,
    /// Stored-fact counts for the join bench. Kept small and separate from
    /// `--sizes`: the worst-case (reversed) order makes the unordered/RG
    /// baselines O(N^2) (and ~degree*N^2 for deep chains), so they are
    /// intractable at the memory-bench scales.
    #[arg(long, default_value = "200,1000")]
    join_sizes: String,
    /// Samples per join-bench cell.
    #[arg(long, default_value_t = 5)]
    join_repeats: usize,
}

#[derive(Debug, Serialize, Deserialize)]
struct CellOut {
    backend: String,
    shape: String,
    n: u64,
    live_bytes: usize,
    bytes_per_atom: f64,
    peak_rss_kb: Option<u64>,
}

fn cell_from_stats(shape: Shape, stats: &LoadStats) -> CellOut {
    CellOut {
        backend: stats.backend.id().to_string(),
        shape: shape.id().to_string(),
        n: stats.n,
        live_bytes: stats.live_bytes,
        bytes_per_atom: stats.bytes_per_atom(),
        peak_rss_kb: stats.peak_rss_kb,
    }
}

/// `--measure-cell backend,n,shape`: one isolated measurement, one JSON line.
fn run_measure_cell(spec: &str) -> ExitCode {
    let parts: Vec<&str> = spec.split(',').collect();
    let (Some(backend), Some(n), Some(shape)) = (
        parts.first().and_then(|s| s.parse::<Backend>().ok()),
        parts.get(1).and_then(|s| s.trim().parse::<u64>().ok()),
        parts.get(2).and_then(|s| Shape::from_id(s.trim())),
    ) else {
        eprintln!("bad --measure-cell spec: {spec}");
        return ExitCode::FAILURE;
    };
    let stats = measure_load_shaped(backend, shape, n);
    println!("{}", serde_json::to_string(&cell_from_stats(shape, &stats)).unwrap());
    ExitCode::SUCCESS
}

fn measure_cell(exe: &std::path::Path, isolate: bool, backend: Backend, shape: Shape, n: u64) -> CellOut {
    if isolate {
        let out = Command::new(exe)
            .arg("--measure-cell")
            .arg(format!("{},{},{}", backend.id(), n, shape.id()))
            .output()
            .expect("spawn measurement subprocess");
        let line = String::from_utf8_lossy(&out.stdout);
        serde_json::from_str(line.trim()).expect("parse cell output")
    } else {
        cell_from_stats(shape, &measure_load_shaped(backend, shape, n))
    }
}

fn main() -> ExitCode {
    let args = Args::parse();
    if let Some(spec) = &args.measure_cell {
        return run_measure_cell(spec);
    }

    let sizes: Vec<u64> = args
        .sizes
        .split(',')
        .filter_map(|s| s.trim().parse::<u64>().ok())
        .filter(|n| *n <= args.max_size)
        .collect();
    let backends = [Backend::ReferenceGrounding, Backend::ReferenceMork];
    let exe = env::current_exe().expect("current exe");

    // --- Memory matrix: bytes/atom across shapes (+ isolated RSS) ---
    // Above `--reference-max-size` the reference (RG) is NOT built (it OOMs at
    // scale); those rows are MORK-only (RG cells show `-`).
    let ref_max = args.reference_max_size;
    println!(
        "== memory matrix (bytes/atom; isolate={}; RG band <= {}) ==",
        args.isolate, ref_max
    );
    println!(
        "{:<16} {:>9} {:>8} {:>8} {:>7} {:>12}",
        "shape", "n", "RG b/a", "RM b/a", "RG/RM", "RM rss_kb"
    );
    for shape in Shape::all() {
        for &n in &sizes {
            let rm = measure_cell(&exe, args.isolate, Backend::ReferenceMork, shape, n);
            let rm_rss = rm.peak_rss_kb.map(|k| k.to_string()).unwrap_or_else(|| "-".into());
            if n <= ref_max {
                let rg = measure_cell(&exe, args.isolate, Backend::ReferenceGrounding, shape, n);
                let ratio = if rm.bytes_per_atom > 0.0 {
                    rg.bytes_per_atom / rm.bytes_per_atom
                } else {
                    0.0
                };
                println!(
                    "{:<16} {:>9} {:>8.1} {:>8.1} {:>6.2}x {:>12}",
                    shape.id(), n, rg.bytes_per_atom, rm.bytes_per_atom, ratio, rm_rss,
                );
            } else {
                // MORK-only band: no RG (excluded), so no ratio.
                println!(
                    "{:<16} {:>9} {:>8} {:>8.1} {:>7} {:>12}",
                    shape.id(), n, "-", rm.bytes_per_atom, "MORK-only", rm_rss,
                );
            }
        }
    }

    // --- RM memory breakdown at the largest size ---
    if let Some(&n) = sizes.last() {
        println!("\n== RM memory breakdown (bytes/atom, n={n}) ==");
        println!("{:<16} {:>10} {:>10} {:>12}", "shape", "measured", "path", "trie/other");
        for shape in Shape::all() {
            // path bytes/atom is fixed per shape; measured includes trie + registry.
            let path = encoded_path_bytes(shape) as f64;
            let rm = cell_from_stats(shape, &measure_load_shaped(Backend::ReferenceMork, shape, n));
            let measured = rm.bytes_per_atom;
            println!(
                "{:<16} {:>10.1} {:>10.1} {:>12.1}",
                shape.id(),
                measured,
                path,
                (measured - path).max(0.0),
            );
        }
    }

    // --- Matching microbench: native vs match_atoms (RM, prefix_shared) ---
    if args.match_bench {
        run_match_bench(&sizes, args.match_repeats);
    }

    // --- MORK-only .paths snapshot round-trip at scale (save -> load -> query) ---
    run_paths_bench(&sizes);

    // --- Join microbench: RG vs RM-native vs RM-unordered ---
    if args.join_bench {
        let degrees: Vec<usize> = args
            .join_degrees
            .split(',')
            .filter_map(|s| s.trim().parse::<usize>().ok())
            .filter(|d| *d >= 2)
            .collect();
        let join_sizes: Vec<u64> = args
            .join_sizes
            .split(',')
            .filter_map(|s| s.trim().parse::<u64>().ok())
            .collect();
        run_join_bench(&join_sizes, &degrees, args.join_repeats);
    }

    // --- Latency matrix (PrefixShared) + gate ---
    println!("\n== latency (prefix_shared) ==");
    println!(
        "{:<8} {:>10} {:<10} {:>10} {:>10} {:>9} {:>11}",
        "backend", "n", "pattern", "p50_us", "p95_us", "results", "candidates"
    );
    let mut series: BTreeMap<(String, String), Vec<(f64, f64)>> = BTreeMap::new();
    for &n in &sizes {
        for backend in backends {
            // MORK-only above the reference band: never build a GroundingSpace at
            // scale (it OOMs); MorkSpace (RM) carries the large band alone.
            if backend == Backend::ReferenceGrounding && n > ref_max {
                continue;
            }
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

/// MORK-only on-disk persistence at scale: snapshot a `MorkSpace` of `n`
/// grounded-free facts to PathMap `.paths` bytes, restore into a fresh space, and
/// confirm a query still resolves -- the flybase-style save/restore/query
/// workflow, giving metta-rs its own at-scale evidence (no `GroundingSpace`
/// involved, by construction).
fn run_paths_bench(sizes: &[u64]) {
    println!("\n== MORK .paths snapshot round-trip (MorkSpace only) ==");
    println!(
        "{:<10} {:>12} {:>10} {:>10} {:>10}",
        "n", "snapshot_kb", "save_ms", "load_ms", "query_us"
    );
    for &n in sizes {
        let src = mork_loaded(n);
        let mut buf: Vec<u8> = Vec::new();
        let t0 = Instant::now();
        if let Err(err) = src.save_paths(&mut buf) {
            println!("{n:<10} save error: {err}");
            continue;
        }
        let save_ms = t0.elapsed().as_millis();

        let dst = MorkSpace::standalone();
        let t1 = Instant::now();
        if let Err(err) = dst.load_paths(&buf[..]) {
            println!("{n:<10} load error: {err}");
            continue;
        }
        let load_ms = t1.elapsed().as_millis();

        // Confirm the restored space answers a query (load was not lossy).
        let (q_us, results) = time_mork_match(&dst, Pattern::AnchoredOneVar, MatchMode::Native);
        assert_eq!(results, 1, "n={n}: restored space query must return 1");
        println!(
            "{:<10} {:>12} {:>10} {:>10} {:>10}",
            n,
            buf.len() / 1024,
            save_ms,
            load_ms,
            q_us
        );
    }
}

/// RM matching microbench: for each size and selectivity pattern, time the
/// native byte-unification path against the decode + `match_atoms` path over the
/// same indexed candidate set. Isolates the per-candidate matching cost (the
/// win is largest where many indexed candidates are confirmed, e.g. `broad`).
fn run_match_bench(sizes: &[u64], repeats: usize) {
    println!("\n== RM match microbench: native vs match_atoms (prefix_shared) ==");
    println!(
        "{:<10} {:<10} {:>10} {:>10} {:>9} {:>9}",
        "pattern", "n", "native_us", "match_us", "speedup", "results"
    );
    let repeats = repeats.max(1);
    for &n in sizes {
        let space = mork_loaded(n);
        for pattern in Pattern::all() {
            let native = sample_match(&space, pattern, MatchMode::Native, repeats);
            let legacy = sample_match(&space, pattern, MatchMode::MatchAtoms, repeats);
            let speedup = if native.0 > 0 {
                legacy.0 as f64 / native.0 as f64
            } else {
                0.0
            };
            assert_eq!(
                native.1, legacy.1,
                "{} n={n}: native produced {} results, match_atoms {}",
                pattern.id(), native.1, legacy.1
            );
            println!(
                "{:<10} {:<10} {:>10} {:>10} {:>8.2}x {:>9}",
                pattern.id(), n, native.0, legacy.0, speedup, native.1
            );
        }
    }
}

/// Join microbench: a length-`n` chain relation with a single root anchor, and a
/// `degree`-factor join written in worst-case (reversed) factor order. Compares
/// RG (`GroundingSpace`), RM-native (planner-ordered), and RM-unordered
/// (`complex_query` fold) - isolating the planner's ordering win from the Phase 7
/// matcher win. All three must agree on the result count (one chain path).
fn run_join_bench(sizes: &[u64], degrees: &[usize], repeats: usize) {
    println!("\n== join microbench: RG vs RM-native vs RM-unordered (chain + root anchor) ==");
    println!(
        "{:<8} {:>10} {:>10} {:>12} {:>13} {:>10} {:>8}",
        "degree", "n", "rg_us", "rm_native_us", "rm_unord_us", "speedup", "results"
    );
    let repeats = repeats.max(1);
    for &degree in degrees {
        let query = join_chain_query(degree);
        for &n in sizes {
            let mork = join_chain_mork(n);
            let grounding = join_chain_grounding(n);

            let rg = median_samples(repeats, || {
                catch(|| time_join_grounding(&grounding, &query))
            });
            let native = median_samples(repeats, || catch(|| time_join_native(&mork, &query)));
            let unordered =
                median_samples(repeats, || catch(|| time_join_unordered(&mork, &query)));

            // Result counts must agree wherever a backend did not panic.
            for (label, cell) in [("RG", &rg), ("RM-native", &native), ("RM-unordered", &unordered)]
            {
                if let (Some(c), Some(nc)) = (cell.as_ref().map(|x| x.1), native.as_ref().map(|x| x.1))
                {
                    assert_eq!(c, nc, "{label} degree={degree} n={n}: result count mismatch");
                }
            }

            let p50 = |cell: &Option<(u64, usize)>| {
                cell.map(|(us, _)| us.to_string()).unwrap_or_else(|| "PANIC".into())
            };
            let speedup = match (unordered.map(|x| x.0), native.map(|x| x.0)) {
                (Some(u), Some(nn)) if nn > 0 => format!("{:.2}x", u as f64 / nn as f64),
                _ => "-".into(),
            };
            let results = native
                .map(|x| x.1.to_string())
                .or_else(|| rg.map(|x| x.1.to_string()))
                .unwrap_or_else(|| "-".into());
            println!(
                "{:<8} {:>10} {:>10} {:>12} {:>13} {:>10} {:>8}",
                degree, n, p50(&rg), p50(&native), p50(&unordered), speedup, results
            );
        }
    }
}

/// A single sample slower than this is reported as-is (not repeated), to bound
/// total bench time on the O(N^2) worst-case baselines.
const SLOW_SAMPLE_US: u64 = 50_000;

/// Median over up to `repeats` panic-safe samples; None if the first sample
/// panicked. If the first sample is slow (> [`SLOW_SAMPLE_US`]), it is returned
/// alone rather than repeated.
fn median_samples<F>(repeats: usize, mut once: F) -> Option<(u64, usize)>
where
    F: FnMut() -> Option<(u64, usize)>,
{
    let first = once()?;
    if first.0 > SLOW_SAMPLE_US {
        return Some(first);
    }
    let mut times = vec![first.0];
    let mut results = first.1;
    for _ in 1..repeats {
        if let Some((us, n)) = once() {
            times.push(us);
            results = n;
        }
    }
    Some((percentile(&times, 0.50), results))
}

/// Run `f` with the panic hook suppressed, converting a panic to `None`.
fn catch<F>(f: F) -> Option<(u64, usize)>
where
    F: FnOnce() -> (u64, usize),
{
    let prev = panic::take_hook();
    panic::set_hook(Box::new(|_| {}));
    let out = panic::catch_unwind(AssertUnwindSafe(f)).ok();
    panic::set_hook(prev);
    out
}

/// Median (us, results) of timing `mode` `repeats` times.
fn sample_match(
    space: &metta_rs::MorkSpace,
    pattern: Pattern,
    mode: MatchMode,
    repeats: usize,
) -> (u64, usize) {
    let mut times = Vec::with_capacity(repeats);
    let mut results = 0usize;
    for _ in 0..repeats {
        let (us, n) = time_mork_match(space, pattern, mode);
        times.push(us);
        results = n;
    }
    (percentile(&times, 0.50), results)
}

/// One measured (pattern) latency cell with candidate count; None if the backend
/// panicked.
fn measure(space: &hyperon_space::DynSpace, pattern: Pattern) -> Option<(u64, usize, u64)> {
    let prev = panic::take_hook();
    panic::set_hook(Box::new(|_| {}));
    metta_rs::counters::reset();
    let result = panic::catch_unwind(AssertUnwindSafe(|| time_query(space, pattern))).ok();
    let candidates = metta_rs::counters::snapshot().candidates_visited;
    panic::set_hook(prev);
    result.map(|(us, n)| (us, n, candidates))
}

fn sample(space: &hyperon_space::DynSpace, pattern: Pattern, repeats: usize) -> Option<(Vec<u64>, usize, u64)> {
    let first = measure(space, pattern)?;
    if first.0 > 50_000 {
        return Some((vec![first.0], first.1, first.2));
    }
    let mut times = vec![first.0];
    let (mut results, mut candidates) = (first.1, first.2);
    for _ in 1..repeats {
        if let Some((us, n, c)) = measure(space, pattern) {
            times.push(us);
            results = n;
            candidates = c;
        }
    }
    Some((times, results, candidates))
}
