//! Phase 11 profiler driver + T0 acceptance gate.
//!
//! Runs the workload taxonomy across backends with the per-phase profiler
//! enabled and emits machine-readable per-(workload, scale, backend) records. A
//! profiling run is also a correctness run (same `run()` path). Beyond raw
//! profiling, this bin is the project's **regression gate**:
//!
//!   profile --emit-json baseline.json        # capture a baseline
//!   profile --check baseline.json             # fail (nonzero) on regression
//!
//! The gate's hard checks are host-stable: per-cell allocation bytes/count
//! (deterministic; only populated in a CountingAlloc build -- i.e. without
//! `--features reducer`/`dhat`) and per-(class, backend) wall scaling exponents
//! (algorithmic, machine-independent). Absolute phase nanoseconds are reported
//! but treated as advisory, since they depend on the host.
//!
//! Phases nest, so self-time is derived by subtraction in analysis:
//!   reduce_self = reduce - query ; query_self = query - codec.

use std::collections::BTreeMap;
use std::process::ExitCode;
use std::str::FromStr;

use clap::Parser;
use metta_rs_harness::outcome::PhaseMetrics;
use metta_rs_harness::report::{fit_scaling_exponent, within_budget};
use metta_rs_harness::taxonomy::{self, Workload};
use metta_rs_harness::{run, Backend, RunRecord};
use serde::{Deserialize, Serialize};

#[derive(Parser, Debug)]
#[command(about = "Phase 11 profiling + T0 regression gate over the workload taxonomy")]
struct Args {
    /// Comma-separated backends to profile.
    #[arg(long, default_value = "RG,RM,TM-C")]
    backends: String,
    /// Small-workload scales (recursion/arith depth).
    #[arg(long, default_value = "8,16,32")]
    small: String,
    /// Large-workload scales (relational/bulk/closure fact counts).
    #[arg(long, default_value = "100,400,1600")]
    large: String,
    /// Repeats per cell; the median-wall run's record is reported.
    #[arg(long, default_value_t = 3)]
    repeats: usize,
    /// Write the full set of cells to this path as a JSON array (the baseline).
    #[arg(long)]
    emit_json: Option<String>,
    /// Compare this run against a baseline JSON and exit nonzero on regression.
    #[arg(long)]
    check: Option<String>,
    /// Allocation-budget tolerance for `--check` (fraction, e.g. 0.25 = +25%).
    #[arg(long, default_value_t = 0.25)]
    tolerance: f64,
    /// Allowed increase in a wall scaling exponent before it is a regression.
    #[arg(long, default_value_t = 0.3)]
    slope_tol: f64,
    /// Also profile the representative real-world corpus (corpus/realworld/) as
    /// fixed-scale cells, for allocation-budget regression tracking.
    #[arg(long, default_value_t = false)]
    realworld: bool,
    /// Which real-world set to profile when `--realworld` is set:
    /// `representative` (default, wall-capped class-balanced subset), `all` (every
    /// vendored program), or `stress` (the curated heavy numeric/match programs).
    #[arg(long, default_value = "representative")]
    rw_set: String,
}

/// One profiled cell (a (class, scale, backend) measurement).
#[derive(Debug, Clone, Serialize, Deserialize)]
struct Cell {
    class: String,
    scale: u64,
    backend: String,
    scenario: String,
    ok: bool,
    result_count: usize,
    wall_us: u64,
    queries: u64,
    candidates_visited: u64,
    #[serde(default)]
    cand_unmatched: u64,
    reducer_steps: u64,
    deopts: u64,
    phases: PhaseMetrics,
    /// Bytes requested during one run (only in a CountingAlloc build, else None).
    #[serde(default)]
    alloc_bytes: Option<u64>,
    /// Allocations during one run (only in a CountingAlloc build, else None).
    #[serde(default)]
    alloc_count: Option<u64>,
}

/// Snapshot cumulative allocation counters, or `None` when the counting
/// allocator is not active (reducer/dhat builds use a different global alloc).
#[cfg(all(not(feature = "reducer"), not(feature = "dhat")))]
fn alloc_snapshot() -> Option<(u64, u64)> {
    Some((
        metta_rs_harness::meter::total_allocated_bytes() as u64,
        metta_rs_harness::meter::total_allocations() as u64,
    ))
}
#[cfg(any(feature = "reducer", feature = "dhat"))]
fn alloc_snapshot() -> Option<(u64, u64)> {
    None
}

fn parse_u64_list(s: &str) -> Vec<u64> {
    s.split(',')
        .filter_map(|t| t.trim().parse::<u64>().ok())
        .collect()
}

fn median_by_wall(mut records: Vec<RunRecord>) -> RunRecord {
    records.sort_by_key(|r| r.metrics.wall_us);
    let mid = records.len() / 2;
    records.swap_remove(mid)
}

fn cell_from(
    class: &str,
    scale: u64,
    backend: Backend,
    rec: &RunRecord,
    alloc: Option<(u64, u64)>,
) -> Cell {
    Cell {
        class: class.to_string(),
        scale,
        backend: backend.id().to_string(),
        scenario: rec.scenario_id.clone(),
        ok: rec.outcome.error.is_none(),
        result_count: rec.metrics.result_count,
        wall_us: rec.metrics.wall_us,
        queries: rec.metrics.queries,
        candidates_visited: rec.metrics.candidates_visited,
        cand_unmatched: rec.metrics.cand_unmatched,
        reducer_steps: rec.metrics.reducer_steps,
        deopts: rec.metrics.deopts,
        phases: rec.metrics.phases,
        alloc_bytes: alloc.map(|(b, _)| b),
        alloc_count: alloc.map(|(_, c)| c),
    }
}

fn us(ns: u64) -> u64 {
    ns / 1000
}

/// Run the matrix and collect one `Cell` per (workload, backend).
fn collect_cells(workloads: &[Workload], backends: &[Backend], repeats: usize) -> Vec<Cell> {
    let mut cells = Vec::new();
    for wl in workloads {
        for &be in backends {
            let mut records: Vec<RunRecord> = Vec::with_capacity(repeats);
            let mut alloc: Option<(u64, u64)> = None;
            for i in 0..repeats {
                // Capture allocations around the last run only (deterministic).
                let pre = if i + 1 == repeats { alloc_snapshot() } else { None };
                let rec = run(be, &wl.scenario);
                if let Some((b0, c0)) = pre {
                    if let Some((b1, c1)) = alloc_snapshot() {
                        alloc = Some((b1.saturating_sub(b0), c1.saturating_sub(c0)));
                    }
                }
                records.push(rec);
            }
            let rec = median_by_wall(records);
            cells.push(cell_from(wl.class, wl.scale, be, &rec, alloc));
        }
    }
    cells
}

/// Profile the representative real-world corpus as fixed-scale (`scale=1`) cells.
/// These are single-scale (no exponent fit) but feed the per-cell allocation
/// budget gate, so real third-party programs guard against allocation regressions.
fn collect_realworld_cells(backends: &[Backend], repeats: usize, rw_set: &str) -> Vec<Cell> {
    let scenarios = match rw_set {
        "all" => metta_rs_harness::realworld::all(),
        "stress" => metta_rs_harness::realworld::stress(),
        _ => metta_rs_harness::realworld::representative(),
    };
    let mut cells = Vec::new();
    for scenario in &scenarios {
        let class = format!("rw.{}", scenario.id.trim_start_matches("realworld."));
        for &be in backends {
            let mut records: Vec<RunRecord> = Vec::with_capacity(repeats);
            let mut alloc: Option<(u64, u64)> = None;
            for i in 0..repeats {
                let pre = if i + 1 == repeats { alloc_snapshot() } else { None };
                let rec = run(be, scenario);
                if let Some((b0, c0)) = pre {
                    if let Some((b1, c1)) = alloc_snapshot() {
                        alloc = Some((b1.saturating_sub(b0), c1.saturating_sub(c0)));
                    }
                }
                records.push(rec);
            }
            let rec = median_by_wall(records);
            cells.push(cell_from(&class, 1, be, &rec, alloc));
        }
    }
    cells
}

fn print_table(cells: &[Cell]) {
    // Phase columns are absolute microseconds (ns/1000). `wall` includes fixed
    // per-run setup (stdlib build) that is intentionally unattributed; compare
    // phases to each other and across scales, not as a fraction of `wall`.
    println!(
        "{:<12} {:>6} {:>5} {:>9} {:>8} {:>8} {:>8} {:>8} {:>9} {:>9} {:>7}  notes",
        "class", "scale", "be", "wall_us", "load_us", "query_us", "codec_us", "reduce_us",
        "cands", "unmatched", "qcalls"
    );
    for cell in cells {
        let p = &cell.phases;
        let notes = if !cell.ok {
            "ERR".to_string()
        } else if cell.deopts > 0 {
            format!("deopt={}", cell.deopts)
        } else {
            String::new()
        };
        println!(
            "{:<12} {:>6} {:>5} {:>9} {:>8} {:>8} {:>8} {:>8} {:>9} {:>9} {:>7}  {}",
            cell.class,
            cell.scale,
            cell.backend,
            cell.wall_us,
            us(p.load_ns),
            us(p.query_ns),
            us(p.codec_ns),
            us(p.reduce_ns),
            cell.candidates_visited,
            cell.cand_unmatched,
            cell.queries,
            notes,
        );
    }
}

fn key(c: &Cell) -> (String, u64, String) {
    (c.class.clone(), c.scale, c.backend.clone())
}

/// Fit the wall scaling exponent per (class, backend) over the scale sweep.
fn wall_exponents(cells: &[Cell]) -> BTreeMap<(String, String), f64> {
    let mut series: BTreeMap<(String, String), Vec<(f64, f64)>> = BTreeMap::new();
    for c in cells {
        if c.ok {
            series
                .entry((c.class.clone(), c.backend.clone()))
                .or_default()
                .push((c.scale as f64, c.wall_us as f64));
        }
    }
    series
        .into_iter()
        .filter_map(|(k, pts)| fit_scaling_exponent(&pts).map(|e| (k, e)))
        .collect()
}

/// Compare `current` against `baseline`; return the list of regressions.
fn check(baseline: &[Cell], current: &[Cell], tol: f64, slope_tol: f64) -> Vec<String> {
    let mut regressions = Vec::new();

    // Per-cell allocation budgets (only when both sides measured allocations).
    let base_by_key: BTreeMap<_, _> = baseline.iter().map(|c| (key(c), c)).collect();
    for c in current {
        let Some(b) = base_by_key.get(&key(c)) else { continue };
        // Skip cells that errored on either side (e.g. GroundingSpace panics at
        // scale): a partial/aborted run's allocations are not comparable.
        if !c.ok || !b.ok {
            continue;
        }
        if let (Some(cur), Some(base)) = (c.alloc_bytes, b.alloc_bytes) {
            if !within_budget(base as f64, cur as f64, tol) {
                regressions.push(format!(
                    "{}/{}/n{} alloc_bytes {} > baseline {} (+{:.0}% > {:.0}% tol)",
                    c.class,
                    c.backend,
                    c.scale,
                    cur,
                    base,
                    100.0 * (cur as f64 / base as f64 - 1.0),
                    100.0 * tol,
                ));
            }
        }
        if let (Some(cur), Some(base)) = (c.alloc_count, b.alloc_count) {
            if !within_budget(base as f64, cur as f64, tol) {
                regressions.push(format!(
                    "{}/{}/n{} alloc_count {} > baseline {} (+{:.0}% > {:.0}% tol)",
                    c.class,
                    c.backend,
                    c.scale,
                    cur,
                    base,
                    100.0 * (cur as f64 / base as f64 - 1.0),
                    100.0 * tol,
                ));
            }
        }
    }

    // Per-(class, backend) wall scaling-exponent regressions (algorithmic).
    let base_exp = wall_exponents(baseline);
    let cur_exp = wall_exponents(current);
    for (k, &cur) in &cur_exp {
        if let Some(&base) = base_exp.get(k) {
            // Only flag a meaningfully super-linear worsening (ignore sub-linear
            // noise where the exponent is small and timing jitter dominates).
            if cur > base + slope_tol && cur > 1.2 {
                regressions.push(format!(
                    "{}/{} wall scaling exponent {:.2} > baseline {:.2} (+{:.2} > {:.2} tol)",
                    k.0, k.1, cur, base, cur - base, slope_tol
                ));
            }
        }
    }

    regressions
}

fn main() -> ExitCode {
    #[cfg(all(feature = "dhat", not(feature = "reducer")))]
    let _dhat = dhat::Profiler::new_heap();

    let args = Args::parse();
    let backends: Vec<Backend> = args
        .backends
        .split(',')
        .filter_map(|s| Backend::from_str(s.trim()).ok())
        .collect();
    let small = parse_u64_list(&args.small);
    let large = parse_u64_list(&args.large);
    let repeats = args.repeats.max(1);

    // Turn on the per-phase profiler for this thread; `run()` resets the phase
    // accumulators (not this flag) at the start of every scenario.
    metta_rs::counters::set_profiling(true);

    let workloads: Vec<Workload> = taxonomy::taxonomy(&small, &large);
    let mut cells = collect_cells(&workloads, &backends, repeats);
    if args.realworld {
        cells.extend(collect_realworld_cells(&backends, repeats, &args.rw_set));
    }
    print_table(&cells);

    if let Some(path) = &args.emit_json {
        match serde_json::to_string_pretty(&cells) {
            Ok(json) => {
                if let Err(e) = std::fs::write(path, json) {
                    eprintln!("error: could not write {path}: {e}");
                    return ExitCode::from(2);
                }
                println!("\nwrote baseline: {path} ({} cells)", cells.len());
            }
            Err(e) => {
                eprintln!("error: serializing cells: {e}");
                return ExitCode::from(2);
            }
        }
    }

    if let Some(path) = &args.check {
        let baseline: Vec<Cell> = match std::fs::read_to_string(path)
            .map_err(|e| e.to_string())
            .and_then(|s| serde_json::from_str(&s).map_err(|e| e.to_string()))
        {
            Ok(b) => b,
            Err(e) => {
                eprintln!("error: reading baseline {path}: {e}");
                return ExitCode::from(2);
            }
        };
        let regressions = check(&baseline, &cells, args.tolerance, args.slope_tol);
        if regressions.is_empty() {
            println!("\nGATE PASS: no regressions vs {path}");
            return ExitCode::SUCCESS;
        }
        eprintln!("\nGATE FAIL: {} regression(s) vs {path}:", regressions.len());
        for r in &regressions {
            eprintln!("  - {r}");
        }
        return ExitCode::FAILURE;
    }

    ExitCode::SUCCESS
}
