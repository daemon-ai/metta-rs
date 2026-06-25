//! Phase 11 profiler driver: run the workload taxonomy across backends with the
//! per-phase profiler enabled, and emit machine-readable per-phase timing +
//! counters per (workload, scale, backend). A profiling run is also a
//! correctness run (it goes through the same `run()` path), and the records here
//! are the raw material for the bottleneck report and optimization roadmap.
//!
//! Phases nest, so self-time is derived by subtraction in analysis:
//!   reduce_self = reduce - query   (interpreter/driver overhead)
//!   query_self  = query  - codec   (trie enumeration + match)
//! For the reference backends (RG/RM) the whole reduction is `Metta::run`
//! (not wrapped), so `reduce_ns` is 0 there; the captured `metta-rs` phases
//! (load/query/codec) still attribute the MORK-backed space portion. For TM-C
//! the full reduce/pump/grounded/commit breakdown is captured.

use std::str::FromStr;

use clap::Parser;
use metta_rs_harness::outcome::PhaseMetrics;
use metta_rs_harness::taxonomy::{self, Workload};
use metta_rs_harness::{run, Backend, RunRecord};
use serde::Serialize;

#[derive(Parser, Debug)]
#[command(about = "Phase 11 per-phase profiling of the workload taxonomy")]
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
    /// Emit one JSON object per cell (machine-readable) in addition to the table.
    #[arg(long, default_value_t = false)]
    json: bool,
}

/// One profiled cell.
#[derive(Debug, Clone, Serialize)]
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
    reducer_steps: u64,
    deopts: u64,
    phases: PhaseMetrics,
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

fn cell_from(class: &str, scale: u64, backend: Backend, rec: &RunRecord) -> Cell {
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
        reducer_steps: rec.metrics.reducer_steps,
        deopts: rec.metrics.deopts,
        phases: rec.metrics.phases,
    }
}

fn us(ns: u64) -> u64 {
    ns / 1000
}

fn main() {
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

    // All phase columns are absolute microseconds (ns/1000). `wall` includes
    // fixed per-run setup (stdlib build) that is intentionally unattributed; the
    // phase columns measure only the metta-rs pipeline work, so compare phases to
    // each other and across scales, not as a fraction of `wall`.
    println!(
        "{:<12} {:>6} {:>5} {:>9} {:>8} {:>8} {:>8} {:>8} {:>8} {:>8} {:>9} {:>7}  notes",
        "class", "scale", "be", "wall_us", "load_us", "query_us", "codec_us", "reduce_us",
        "pump_us", "gexec_us", "cands", "qcalls"
    );

    let mut cells: Vec<Cell> = Vec::new();
    for wl in &workloads {
        for &be in &backends {
            let records: Vec<RunRecord> =
                (0..repeats).map(|_| run(be, &wl.scenario)).collect();
            let rec = median_by_wall(records);
            let cell = cell_from(wl.class, wl.scale, be, &rec);

            let p = &cell.phases;
            let notes = if !cell.ok {
                "ERR".to_string()
            } else if cell.deopts > 0 {
                format!("deopt={}", cell.deopts)
            } else {
                String::new()
            };
            println!(
                "{:<12} {:>6} {:>5} {:>9} {:>8} {:>8} {:>8} {:>8} {:>8} {:>8} {:>9} {:>7}  {}",
                cell.class,
                cell.scale,
                cell.backend,
                cell.wall_us,
                us(p.load_ns),
                us(p.query_ns),
                us(p.codec_ns),
                us(p.reduce_ns),
                us(p.pump_ns),
                us(p.grounded_exec_ns),
                cell.candidates_visited,
                cell.queries,
                notes,
            );
            cells.push(cell);
        }
    }

    if args.json {
        println!("\n--- json ---");
        for c in &cells {
            println!("{}", serde_json::to_string(c).unwrap());
        }
    }
}
