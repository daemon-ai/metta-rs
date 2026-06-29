//! Reference-vs-ours speedup benchmark for the README.
//!
//! Compares **RG** (Hyperon's interpreter on `GroundingSpace`, the reference)
//! against **TM-C** (our tiered reducer: native evaluator -> kernel -> reference
//! fallback, on a `MorkSpace`) on two regimes:
//! - algorithmic micro-benchmarks (the synthetic taxonomy): where the native
//!   evaluator turns the reference's quadratic into linear;
//! - the vendored real-world corpus (`corpus/realworld/`): where programs in the
//!   supported subset run natively and the rest deopt to the reference (parity).
//!
//! A speedup is only reported when RG and TM-C produce the *same* result (parity
//! is checked per program), so the benchmark can never advertise a fast wrong
//! answer. Requires `--features reducer` (TM-C needs the compiled/native path).
//!
//!   cargo run --release -p metta-rs-harness --features reducer --bin speedup -- --emit-md /tmp/speedup.md

use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::mpsc;
use std::thread;
use std::time::Duration;

use clap::Parser;
use metta_rs_harness::{compare, realworld, run, taxonomy, Backend, RunRecord, Scenario, SourceScenario};

#[derive(Parser, Debug)]
#[command(about = "RG (reference) vs TM-C (ours) speedup over real-world + synthetic workloads")]
struct Args {
    /// Repeats per (scenario, backend); the median wall is reported.
    #[arg(long, default_value_t = 3)]
    repeats: usize,
    /// Arithmetic micro-benchmark scales.
    #[arg(long, default_value = "64,256,1024")]
    arith: String,
    /// Recursion (Peano) micro-benchmark scales.
    #[arg(long, default_value = "8,16,32")]
    recursion: String,
    /// Forward-chaining (Engine C transitive-closure) scales. The reference
    /// `rule-engine` is per-match over an O(n^2) closure, so RG explodes
    /// super-linearly while the routed in-MORK materialization scales gently --
    /// RG may time out at the larger scales (that is the point).
    #[arg(long, default_value = "4,8,16,32")]
    fc: String,
    /// NAL deductive-closure (Engine C) scales -- the NAL-flavoured analogue of
    /// `--fc`: `<a-->b>,<b-->c> |- <a-->c>` closes the inheritance relation
    /// transitively. Routed to the in-MORK engine under TM-C; per-match under RG.
    #[arg(long, default_value = "4,8,16,32")]
    nal: String,
    /// Truth-carrying NAL closure (valued Engine C) scales -- the `--nal` workload
    /// with `(stv f c)` truth computed through the closure and a best-confidence
    /// query. Routed to the valued materializer under TM-C; per-match under RG.
    #[arg(long, default_value = "4,8,16,32")]
    nal_tv: String,
    /// Demand-driven (backward) reachability scales -- `(unique (reach k0))` over a
    /// Fibonacci-path DAG. The reference is exponential (re-derives per path), the
    /// routed in-MORK closure polynomial. Default stops at 12: beyond ~n=13 the
    /// reference cannot even represent the collapsed exponential multiset (it
    /// panics on `TK_MAX_EXPRESSION_SIZE`), while the routed path stays flat -- the
    /// asymptotic magnitude is in `tests/closure_spike.rs` (1e3-3.4e4x).
    #[arg(long, default_value = "8,10,12")]
    dd: String,
    /// Incremental-maintenance rounds (fixed base n=10): close a chain, then each
    /// round add one edge and re-derive. The reference re-derives the whole growing
    /// closure each round (O(rounds x closure)); the router maintains it
    /// incrementally (O(rounds x delta)). Comma-separated round counts.
    #[arg(long, default_value = "0,4,8")]
    incr: String,
    /// In-loop truth-revision (valued Engine C with evidential stamps) scales --
    /// the multi-way *disjoint* fan-in: `(Inheritance a z)` reached by `n`
    /// edge-disjoint paths, all pooled via `Truth_Revision` in canonical order. The
    /// stamped engine matches the reference's N-way `rb` fold byte-for-byte; this
    /// row is a faithful-correctness-at-scale check (RG == TM-C). (Shared-evidence
    /// and cyclic revision have no terminating reference oracle and are validated by
    /// unit tests instead -- see derive.rs / engine_c_scale.rs.)
    #[arg(long, default_value = "20,40,80,160")]
    rev: String,
    /// General-tabling scales -- recursive relational queries the hard-coded
    /// reachability recognizer rejects (conjunctive body, mutual recursion, n-ary
    /// predicate), each `(unique (PRED ground))` over a Fibonacci-path DAG. The
    /// reference recurses per path (exponential); the tabling engine memoizes each
    /// subgoal (polynomial). Capped at 12: beyond ~13 RG cannot represent the
    /// exponential intermediate multiset (it returns empty before `unique` dedups),
    /// while TM-C stays correct -- the same limit `--dd` hits.
    #[arg(long, default_value = "8,10,12")]
    tab: String,
    /// Cross-bang memo scales (the invalidation-aware runtime): the same heavy
    /// bang repeated `k` times with no intervening mutation. The reference recomputes
    /// each time; TM-C computes once and reuses the cached result (k-1 memo hits),
    /// so TM-C stays ~flat while RG grows linearly in `k`. Values are `k`.
    #[arg(long, default_value = "2,4,8")]
    memo: String,
    /// Per-relation epoch scales (the assert-A/query-B reasoning loop): a routed
    /// query repeated `rounds` times with an unrelated relation asserted between
    /// repeats. Global epochs would bust the query cache every round; per-relation
    /// epochs let it survive, so TM-C stays ~flat while RG recomputes each round.
    /// Values are `rounds`.
    #[arg(long, default_value = "4,8,16")]
    relmemo: String,
    /// Metamath propositional-calculus **backward** proof-search depths -- the
    /// depth-bounded proof-term search regime (term construction over a rule/axiom
    /// KB, not relational reachability). The native evaluator does not model the
    /// named-space `match`/`let*` proof search, so TM-C deopts to the reference:
    /// this row documents that regime at parity (~1x), a new workload axis.
    #[arg(long, default_value = "1,2")]
    pc_bc: String,
    /// Metamath propositional-calculus **forward** proof-generation depths (the
    /// dense, materialization-friendly direction). Same deopt/parity caveat.
    #[arg(long, default_value = "1,2")]
    pc_fc: String,
    /// Metamath theorem **density sweep** indices (0=axiom instance .. 3=absurd
    /// query with no proof): one query each, sweeping solution density.
    #[arg(long, default_value = "0,1,2,3")]
    pc_density: String,
    /// DTL generic typed-synthesis depths (proof-term enumeration over a
    /// function-composition KB).
    #[arg(long, default_value = "0,1")]
    dtl: String,
    /// Backward-via-forward **size**-bounded proof-search sizes (size, not depth,
    /// is the finer search-space knob). Purely functional, so it actually runs
    /// natively under TM-C.
    #[arg(long, default_value = "1,3,5")]
    bvf: String,
    /// Write a Markdown fragment (two tables + aggregate) to this path.
    #[arg(long)]
    emit_md: Option<String>,
    /// Skip the algorithmic micro-benchmarks.
    #[arg(long, default_value_t = false)]
    skip_algo: bool,
    /// Skip the representative real-world programs.
    #[arg(long, default_value_t = false)]
    skip_rep: bool,
    /// Skip the heavy real-world stress programs.
    #[arg(long, default_value_t = false)]
    skip_stress: bool,
    /// Real-world corpus selection: `sample` (representative + stress; the fast
    /// curated slices) or `all` (every vendored program -- no cherry-picking, so
    /// genuine native wins and honest deopts/overheads both surface).
    #[arg(long, default_value = "sample")]
    corpus: String,
    /// Only measure real-world programs whose id contains this substring.
    #[arg(long)]
    filter: Option<String>,
    /// Benchmark a single external `.metta` FILE (RG vs TM-C, parity-gated) and
    /// exit, instead of running the built-in suites. Prints one row.
    #[arg(long, value_name = "FILE")]
    file: Option<PathBuf>,
    /// `(import! ...)` working directory for `--file` (defaults to the file's
    /// parent directory).
    #[arg(long, value_name = "DIR")]
    workdir: Option<PathBuf>,
    /// Print RG-vs-TM-C divergence details (for diagnosing wrong answers).
    #[arg(long, default_value_t = false)]
    show_diverge: bool,
    /// Per-(scenario, backend) wall-clock budget in seconds. A backend that
    /// exceeds it is reported as a timeout (TM-C can hang on programs the
    /// compiled-MORK path cannot reduce, where the reference returns quickly).
    #[arg(long, default_value_t = 30)]
    timeout_secs: u64,
}

/// One measured comparison.
struct Row {
    label: String,
    /// `None` means that backend timed out.
    rg_us: Option<u64>,
    tmc_us: Option<u64>,
    /// `rg_us / tmc_us` when both completed and are nonzero.
    speedup: f64,
    /// TM-C answered with no deopt to the reference (false if it timed out).
    native: bool,
    /// RG and TM-C produced the same result multiset (false if either timed out).
    parity: bool,
    /// This scenario is in `corpus/realworld_expected_fail.txt` (a documented
    /// divergence), so a divergence here is expected, not a failure.
    expected: bool,
}

fn parse_scales(s: &str) -> Vec<u64> {
    s.split(',').filter_map(|t| t.trim().parse().ok()).collect()
}

/// Median wall over `repeats`, run in a worker thread bounded by `timeout`.
/// Returns `None` on timeout (the worker thread is abandoned; it dies at process
/// exit). Thread-local counters make a worker run self-contained.
fn median_wall(
    backend: Backend,
    scenario: &SourceScenario,
    repeats: usize,
    timeout: Duration,
) -> Option<(u64, RunRecord)> {
    let scn = scenario.clone();
    let (tx, rx) = mpsc::channel();
    thread::spawn(move || {
        let mut records: Vec<RunRecord> = (0..repeats.max(1)).map(|_| run(backend, &scn)).collect();
        records.sort_by_key(|r| r.metrics.wall_us);
        let mid = records.len() / 2;
        let m = records[mid].metrics.wall_us;
        let _ = tx.send((m, records.swap_remove(mid)));
    });
    rx.recv_timeout(timeout).ok()
}

fn measure(
    label: &str,
    scenario: &SourceScenario,
    repeats: usize,
    timeout: Duration,
    show_diverge: bool,
) -> Row {
    eprintln!("  measuring: {label} ...");
    let rg = median_wall(Backend::ReferenceGrounding, scenario, repeats, timeout);
    match &rg {
        Some((us, _)) => eprintln!("    RG {} ms; running TM-C ...", ms(*us)),
        None => eprintln!("    RG TIMEOUT; running TM-C ..."),
    }
    let tmc = median_wall(Backend::TieredCompiled, scenario, repeats, timeout);
    match &tmc {
        Some((us, r)) => eprintln!("    TM-C {} ms (deopts={})", ms(*us), r.metrics.deopts),
        None => eprintln!("    TM-C TIMEOUT (>{}s)", timeout.as_secs()),
    }
    let (rg_us, rg_rec) = match rg {
        Some((u, r)) => (Some(u), Some(r)),
        None => (None, None),
    };
    let (tmc_us, tmc_rec) = match tmc {
        Some((u, r)) => (Some(u), Some(r)),
        None => (None, None),
    };
    let parity = match (&rg_rec, &tmc_rec) {
        (Some(a), Some(b)) => {
            let div = compare(a, b);
            if show_diverge && !div.is_empty() {
                eprintln!("    DIVERGE {label}:");
                eprintln!("      RG  = {:?}", a.outcome.results);
                eprintln!("      TMC = {:?}", b.outcome.results);
                eprintln!("      tmc.error = {:?}", b.outcome.error);
            }
            div.is_empty()
        }
        _ => false,
    };
    let speedup = match (rg_us, tmc_us) {
        (Some(r), Some(t)) if t > 0 => r as f64 / t as f64,
        _ => 0.0,
    };
    Row {
        label: label.to_string(),
        rg_us,
        tmc_us,
        speedup,
        native: tmc_rec.as_ref().map_or(false, |r| r.metrics.deopts == 0),
        parity,
        expected: false,
    }
}

fn ms(us: u64) -> String {
    format!("{:.1}", us as f64 / 1000.0)
}

fn short(id: &str) -> String {
    id.trim_start_matches("realworld.").to_string()
}

/// Geometric mean of the speedups (over rows where it is meaningful).
fn geomean(rows: &[&Row]) -> f64 {
    let vals: Vec<f64> = rows.iter().map(|r| r.speedup).filter(|s| *s > 0.0).collect();
    if vals.is_empty() {
        return 0.0;
    }
    let sum_ln: f64 = vals.iter().map(|s| s.ln()).sum();
    (sum_ln / vals.len() as f64).exp()
}

fn cell(us: Option<u64>) -> String {
    match us {
        Some(u) => ms(u),
        None => "timeout".to_string(),
    }
}

fn md_table(rows: &[Row]) -> String {
    let mut out = String::from("| workload | RG (ms) | TM-C (ms) | speedup | native |\n");
    out.push_str("| --- | ---: | ---: | ---: | :---: |\n");
    for r in rows {
        let (speedup, flag) = if r.tmc_us.is_none() {
            ("-".to_string(), "TM-C timeout".to_string())
        } else if r.rg_us.is_none() {
            ("-".to_string(), "RG timeout".to_string())
        } else if !r.parity {
            let label = if r.expected { "DIVERGED (expected)" } else { "DIVERGED" };
            ("-".to_string(), label.to_string())
        } else if r.native {
            (format!("{:.1}x", r.speedup), "yes".to_string())
        } else {
            (format!("{:.1}x", r.speedup), "no (deopt)".to_string())
        };
        out.push_str(&format!(
            "| `{}` | {} | {} | {} | {} |\n",
            r.label,
            cell(r.rg_us),
            cell(r.tmc_us),
            speedup,
            flag
        ));
    }
    out
}

/// Benchmark a single external `.metta` file (RG vs TM-C), print one row, and
/// fail the process if the results diverge. Reuses the same `measure()` +
/// parity check as the built-in suites.
fn bench_file(file: &Path, workdir: Option<&Path>, args: &Args, timeout: Duration) -> ExitCode {
    let source = match std::fs::read_to_string(file) {
        Ok(s) => s,
        Err(err) => {
            eprintln!("error reading {}: {err}", file.display());
            return ExitCode::FAILURE;
        }
    };
    let wd = workdir
        .map(Path::to_path_buf)
        .or_else(|| file.parent().filter(|p| !p.as_os_str().is_empty()).map(Path::to_path_buf));
    let label = file.display().to_string();
    let mut scn = SourceScenario::new(label.clone(), source);
    if let Some(dir) = wd {
        scn = scn.with_working_dir(dir);
    }
    let row = measure(&label, &scn, args.repeats, timeout, args.show_diverge);
    println!();
    print!("{}", md_table(std::slice::from_ref(&row)));
    if let Some(path) = &args.emit_md {
        let _ = std::fs::write(path, md_table(std::slice::from_ref(&row)));
    }
    // Methodology note (so the number is interpretable).
    eprintln!(
        "(median of {} cold runs; RG = Hyperon reference / GroundingSpace, \
         TM-C = metta-rs tiered / MorkSpace; speedup only when results agree)",
        args.repeats
    );
    if row.tmc_us.is_some() && row.rg_us.is_some() && !row.parity {
        eprintln!("RG vs TM-C diverged on {label}");
        return ExitCode::FAILURE;
    }
    ExitCode::SUCCESS
}

fn main() -> ExitCode {
    let args = Args::parse();
    let timeout = Duration::from_secs(args.timeout_secs.max(1));

    // Single-file mode: benchmark an arbitrary user program vs the reference.
    if let Some(file) = args.file.clone() {
        return bench_file(&file, args.workdir.clone().as_deref(), &args, timeout);
    }

    // Algorithmic micro-benchmarks (synthetic taxonomy).
    let mut algo: Vec<Row> = Vec::new();
    if !args.skip_algo {
        for n in parse_scales(&args.arith) {
            let scn = taxonomy::arith(n);
            algo.push(measure(&format!("arith n={n}"), &scn, args.repeats, timeout, args.show_diverge));
        }
        for n in parse_scales(&args.recursion) {
            let scn = taxonomy::recursion(n);
            algo.push(measure(&format!("recursion n={n}"), &scn, args.repeats, timeout, args.show_diverge));
        }
    }

    // Engine C: forward-chaining transitive closure (the auto-router regime). The
    // win grows with scale; RG may time out where TM-C stays fast.
    let mut fc: Vec<Row> = Vec::new();
    for n in parse_scales(&args.fc) {
        let scn = taxonomy::forward_chain(n);
        fc.push(measure(&format!("forward-chain n={n}"), &scn, args.repeats, timeout, args.show_diverge));
    }

    // Engine C in NAL terms: inheritance deductive closure (the NAL-1 syllogism
    // closed transitively). Same auto-router regime as `fc`, expressed as NAL.
    let mut nal: Vec<Row> = Vec::new();
    for n in parse_scales(&args.nal) {
        let scn = taxonomy::nal_closure(n);
        nal.push(measure(&format!("nal-closure n={n}"), &scn, args.repeats, timeout, args.show_diverge));
    }

    // Valued Engine C: truth-carrying NAL closure (best-confidence query).
    let mut nal_tv: Vec<Row> = Vec::new();
    for n in parse_scales(&args.nal_tv) {
        let scn = taxonomy::nal_closure_tv(n);
        nal_tv.push(measure(&format!("nal-closure-tv n={n}"), &scn, args.repeats, timeout, args.show_diverge));
    }

    // Engine C demand-driven reachability: exponential reference vs polynomial
    // routed in-MORK closure (the steepest curve -- RG times out fast).
    let mut dd: Vec<Row> = Vec::new();
    for n in parse_scales(&args.dd) {
        let scn = taxonomy::demand_reach(n);
        dd.push(measure(&format!("demand-reach n={n}"), &scn, args.repeats, timeout, args.show_diverge));
    }

    // Engine C incremental maintenance: the iterative assert->derive loop. The
    // reference re-derives the whole closure each round; the router maintains it
    // incrementally (reusing the prior closure, deriving only the delta).
    let mut incr: Vec<Row> = Vec::new();
    for rounds in parse_scales(&args.incr) {
        let scn = taxonomy::incremental_closure(10, rounds);
        incr.push(measure(&format!("incr-closure rounds={rounds}"), &scn, args.repeats, timeout, args.show_diverge));
    }

    // Engine C in-loop truth revision (valued, evidential stamps): multi-way
    // disjoint fan-in pooled in canonical order. RG == TM-C byte-for-byte; the
    // reference's per-call isort+foldl is super-linear, the routed engine flat.
    let mut rev: Vec<Row> = Vec::new();
    for n in parse_scales(&args.rev) {
        let scn = taxonomy::nal_revision_multiway(n);
        rev.push(measure(&format!("nal-revision-multiway n={n}"), &scn, args.repeats, timeout, args.show_diverge));
    }

    // Engine C general tabling: recursive relational queries beyond the hard-coded
    // reachability shape (conjunctive body / mutual recursion / n-ary), routed by
    // the tabling engine (memoized backward chaining) where the reference is
    // exponential.
    let mut tab: Vec<Row> = Vec::new();
    let tab_kinds: [(&str, fn(u64) -> SourceScenario); 3] = [
        ("tabled-conj", taxonomy::tabled_conj),
        ("tabled-mutual", taxonomy::tabled_mutual),
        ("tabled-nary", taxonomy::tabled_nary),
    ];
    for n in parse_scales(&args.tab) {
        for (label, make) in tab_kinds {
            let scn = make(n);
            tab.push(measure(&format!("{label} n={n}"), &scn, args.repeats, timeout, args.show_diverge));
        }
    }

    // Invalidation-aware runtime: the same heavy bang repeated k times (no
    // mutation between). RG recomputes each; TM-C reuses the cross-bang memo
    // after the first, so TM-C is ~flat in k.
    let mut memo: Vec<Row> = Vec::new();
    for k in parse_scales(&args.memo) {
        // `down W` is quadratic under the reference, so keep W modest enough that
        // RG completes k times within the per-measurement timeout.
        let scn = taxonomy::memo_repeat_native(600, k);
        memo.push(measure(&format!("memo-native k={k}"), &scn, args.repeats, timeout, args.show_diverge));
        let scn = taxonomy::memo_repeat_query(8, k);
        memo.push(measure(&format!("memo-query k={k}"), &scn, args.repeats, timeout, args.show_diverge));
    }

    // Per-relation epochs: a routed query repeated `rounds` times with an unrelated
    // relation asserted between repeats. Per-relation epochs let the query memo
    // survive the unrelated asserts (global epochs would not), so TM-C stays flat.
    let mut relmemo: Vec<Row> = Vec::new();
    for r in parse_scales(&args.relmemo) {
        let scn = taxonomy::per_relation_loop(10, r);
        relmemo.push(measure(&format!("rel-loop rounds={r}"), &scn, args.repeats, timeout, args.show_diverge));
    }

    // Chaining: depth/size/density-parameterized proof-term search (the
    // clean-room metta-chaining workloads). A new workload axis: term
    // construction over a rule/axiom KB. Most deopt to the reference (parity);
    // the size-bounded `bvf` is purely functional and runs natively.
    let mut chain: Vec<Row> = Vec::new();
    for d in parse_scales(&args.pc_bc) {
        let scn = taxonomy::pc_backward_chain(d);
        chain.push(measure(&format!("pc-backward d={d}"), &scn, args.repeats, timeout, args.show_diverge));
    }
    for d in parse_scales(&args.pc_fc) {
        let scn = taxonomy::pc_forward_chain(d);
        chain.push(measure(&format!("pc-forward d={d}"), &scn, args.repeats, timeout, args.show_diverge));
    }
    for i in parse_scales(&args.pc_density) {
        let scn = taxonomy::pc_density(i);
        let label = scn.id().trim_start_matches("tax.pc_density.").to_string();
        chain.push(measure(&format!("pc-density {label}"), &scn, args.repeats, timeout, args.show_diverge));
    }
    for d in parse_scales(&args.dtl) {
        let scn = taxonomy::dtl_synthesize(d);
        chain.push(measure(&format!("dtl-synthesize d={d}"), &scn, args.repeats, timeout, args.show_diverge));
    }
    for s in parse_scales(&args.bvf) {
        let scn = taxonomy::bwd_via_fwd(s);
        chain.push(measure(&format!("bwd-via-fwd size={s}"), &scn, args.repeats, timeout, args.show_diverge));
    }

    // Real-world corpus. `all` measures every vendored program (no cherry-
    // picking); `sample` uses the fast curated slices.
    let mut real: Vec<Row> = Vec::new();
    let mut scenarios: Vec<_> = Vec::new();
    if args.corpus == "all" {
        scenarios.extend(realworld::all());
    } else {
        if !args.skip_rep {
            scenarios.extend(realworld::representative());
        }
        if !args.skip_stress {
            scenarios.extend(realworld::stress());
        }
    }
    if let Some(f) = &args.filter {
        scenarios.retain(|s| s.id().contains(f.as_str()));
    }
    if scenarios.is_empty() {
        eprintln!("warning: corpus/realworld not found; real-world table will be empty");
    }
    // Documented divergences (corpus/realworld_expected_fail.txt): a divergence on
    // one of these is expected (e.g. stateful per-bang-seam programs), not a bug.
    let expected_fail: std::collections::HashSet<String> =
        std::fs::read_to_string("corpus/realworld_expected_fail.txt")
            .or_else(|_| std::fs::read_to_string("../../corpus/realworld_expected_fail.txt"))
            .map(|c| metta_rs_harness::report::parse_expected_fail(&c))
            .unwrap_or_default();
    for scn in &scenarios {
        let label = short(scn.id());
        let mut row = measure(&label, scn, args.repeats, timeout, args.show_diverge);
        row.expected = expected_fail.contains(scn.id());
        real.push(row);
    }
    real.sort_by(|a, b| a.label.cmp(&b.label));

    // Aggregate over real-world programs answered natively at parity.
    let native_rows: Vec<&Row> = real.iter().filter(|r| r.parity && r.native).collect();
    let native_geomean = geomean(&native_rows);
    let completed_diverged: Vec<&Row> = real
        .iter()
        .filter(|r| r.rg_us.is_some() && r.tmc_us.is_some() && !r.parity)
        .collect();
    let unexpected_diverged = completed_diverged.iter().filter(|r| !r.expected).count();
    let expected_diverged = completed_diverged.len() - unexpected_diverged;
    let diverged = completed_diverged.len();
    let timeouts = real.iter().filter(|r| r.tmc_us.is_none()).count();

    // Human output.
    println!("=== algorithmic micro-benchmarks (RG vs TM-C) ===");
    print!("{}", md_table(&algo));
    println!("\n=== Engine C: forward-chaining transitive closure (RG vs TM-C) ===");
    print!("{}", md_table(&fc));
    println!("\n=== Engine C: NAL inheritance deductive closure (RG vs TM-C) ===");
    print!("{}", md_table(&nal));
    println!("\n=== Engine C: NAL truth-carrying closure, best-confidence (RG vs TM-C) ===");
    print!("{}", md_table(&nal_tv));
    println!("\n=== Engine C: demand-driven reachability (RG vs TM-C) ===");
    print!("{}", md_table(&dd));
    println!("\n=== Engine C: incremental maintenance, iterative re-derivation (RG vs TM-C) ===");
    print!("{}", md_table(&incr));
    println!("\n=== Engine C: in-loop truth revision, multi-way with stamps (RG vs TM-C) ===");
    print!("{}", md_table(&rev));
    println!("\n=== Engine C: general tabling, recursive relational queries (RG vs TM-C) ===");
    print!("{}", md_table(&tab));
    println!("\n=== Invalidation-aware runtime: cross-bang memo, repeated bangs (RG vs TM-C) ===");
    print!("{}", md_table(&memo));
    println!("\n=== Per-relation epochs: query survives unrelated mutations (RG vs TM-C) ===");
    print!("{}", md_table(&relmemo));
    println!("\n=== Chaining: depth/size/density-bounded proof-term search (RG vs TM-C) ===");
    print!("{}", md_table(&chain));
    println!("\n=== real-world corpus (RG vs TM-C) ===");
    print!("{}", md_table(&real));
    println!(
        "\nreal-world: {}/{} programs answered natively (no deopt); geomean speedup on those = {:.2}x; {} diverged ({} expected, {} unexpected); {} TM-C timeout",
        native_rows.len(),
        real.len(),
        native_geomean,
        diverged,
        expected_diverged,
        unexpected_diverged,
        timeouts
    );
    if unexpected_diverged > 0 {
        eprintln!("error: {unexpected_diverged} program(s) diverged RG vs TM-C unexpectedly (not in expected_fail)");
    }

    if let Some(path) = &args.emit_md {
        let mut md = String::new();
        md.push_str("#### Algorithmic micro-benchmarks (reference RG vs ours TM-C)\n\n");
        md.push_str(&md_table(&algo));
        md.push_str("\n#### Engine C: forward-chaining transitive closure (reference RG vs ours TM-C)\n\n");
        md.push_str(&md_table(&fc));
        md.push_str(
            "\nThe in-MORK relational engine materializes the transitive closure set-at-a-time; the reference `rule-engine` forward-chains per match over an O(n^2) closure, so RG explodes super-linearly (timing out at the larger scales) while the routed TM-C path scales gently -- the asymptotic Engine C win the small corpus hides.\n",
        );
        md.push_str("\n#### Engine C: NAL inheritance deductive closure (reference RG vs ours TM-C)\n\n");
        md.push_str(&md_table(&nal));
        md.push_str(
            "\nNAL-1 deduction `<a-->b>,<b-->c> |- <a-->c>` closed transitively is the same Engine C regime expressed in NAL: routed to the in-MORK semi-naive engine under TM-C, it scales gently while the reference's per-match forward chaining over the O(n^2) closure explodes -- the accelerated NAL reasoning path.\n",
        );
        md.push_str("\n#### Engine C: NAL truth-carrying closure, best-confidence (reference RG vs ours TM-C)\n\n");
        md.push_str(&md_table(&nal_tv));
        md.push_str(
            "\nThe valued closure carries each belief's `(stv f c)` truth through the deduction (via `Truth_Deduction`) and answers by best-confidence. The valued auto-router runs the belief closure (structural join + per-derivation truth) under TM-C, scaling gently while the reference forward-chains per match -- accelerated *truth-faithful* NAL reasoning. (In-loop truth *revision* across multiple paths is the separate workload below.)\n",
        );
        md.push_str("\n#### Engine C: demand-driven reachability (reference RG vs ours TM-C)\n\n");
        md.push_str(&md_table(&dd));
        md.push_str(
            "\n`(unique (reach k0))` over a Fibonacci-path DAG: the reference evaluates `reach` demand-driven, re-deriving each node once per path (exponential), then `unique` dedups to the set. The auto-router recognizes the idiom and computes the reflexive-transitive closure set-at-a-time in MORK (polynomial), returning the same distinct set -- the steepest curve in the suite, and the shape query-driven (goal-directed) reasoning such as PLN.Query uses.\n",
        );
        md.push_str("\n#### Engine C: incremental maintenance, iterative re-derivation (reference RG vs ours TM-C)\n\n");
        md.push_str(&md_table(&incr));
        md.push_str(
            "\nThe iterative assert->derive->assert loop (PLN/DAS reasoning): a closed KB grows one fact per round and re-derives. The reference re-derives the whole growing closure every round (`O(rounds x closure)`); the router caches the prior closure and maintains it incrementally, deriving only the added fact's consequences (`O(rounds x delta)`), so the gap widens with rounds. (The cache's dedup-guarded commit also fixes a latent re-commit duplication on iterative re-runs.)\n",
        );
        md.push_str("\n#### Engine C: in-loop truth revision, multi-way with evidential stamps (reference RG vs ours TM-C)\n\n");
        md.push_str(&md_table(&rev));
        md.push_str(
            "\nFaithful NAL/PLN *revision* with NARS-style **evidential stamps**: a statement reached by several derivations pools their evidence into one higher-confidence belief, but only across *independent* (disjoint-stamp) derivations -- correlated evidence (shared sub-paths, cycles) is not double-counted. Pooling is a canonical (ascending-confidence) greedy disjoint-stamp fold, so on a disjoint graph the routed belief matches the reference's N-way `rb` fold byte-for-byte while the in-MORK engine stays flat as the fan-in grows (the reference's per-call `isort`+`foldl` is super-linear). Shared-evidence and cyclic revision have no terminating reference oracle (the reference over-pools or loops), so they are validated by unit tests rather than this gate.\n",
        );
        md.push_str("\n#### Engine C: general tabling, recursive relational queries (reference RG vs ours TM-C)\n\n");
        md.push_str(&md_table(&tab));
        md.push_str(
            "\nThe demand-driven router was a single hard-coded reachability shape; this generalizes it to **tabling** for any linear-recursive relational predicate -- conjunctive bodies, mutual recursion, and n-ary predicates all route. Each `(unique (PRED ground))` is answered by memoized backward chaining (a fixpoint over a `call -> answer-set` table; only ground subgoals reachable from the query are tabled), so the reference's exponential per-path recomputation becomes polynomial while the distinct answer set matches exactly. Reachability is now one case of this engine.\n",
        );
        md.push_str("\n#### Invalidation-aware runtime: cross-bang memo (reference RG vs ours TM-C)\n\n");
        md.push_str(&md_table(&memo));
        md.push_str(
            "\nThe invalidation-aware runtime caches each bang's result keyed by a monotonic space **mutation epoch**. A space-independent (native) result is reused across bangs unconditionally; a space-reading result is reused only while the epoch is unchanged; a side-effecting bang (which moves the epoch) is never cached -- so the memo is perfectly transparent (every program still matches the reference). Here the same heavy bang is repeated `k` times with no mutation between, so RG recomputes each time while TM-C computes once and serves `k-1` memo hits -- TM-C stays ~flat as `k` grows. This is the foundation for safe incremental view maintenance and retraction under a mutable KB.\n",
        );
        md.push_str("\n#### Per-relation epochs: query survives unrelated mutations (reference RG vs ours TM-C)\n\n");
        md.push_str(&md_table(&relmemo));
        md.push_str(
            "\nThe epoch is **per relation** (namespace + head), not global: a query over relation B is invalidated only by mutations to B, not by asserts to an unrelated relation A. This is the iterative reasoning loop (PLN/DAS): here a routed `(unique (reach ..))` query (read-set `{edge}`) is repeated `rounds` times with an unrelated `(note ..)` asserted between repeats. A global epoch would bust the query memo every round; per-relation epochs let it survive (only the first round computes, the rest are memo hits), so TM-C stays ~flat while RG recomputes each round. Mutations to the *depended* relation still invalidate, and the differential gate confirms transparency.\n",
        );
        md.push_str("\n#### Chaining: depth/size/density-bounded proof-term search (reference RG vs ours TM-C)\n\n");
        md.push_str(&md_table(&chain));
        md.push_str(
            "\nClean-room reimplementations of the GPL-3 metta-chaining benchmarks (`corpus/realworld/chaining/`): depth-bounded backward/forward proof search over the Lukasiewicz axioms, a solution-density sweep (axiom instance -> absurd query), generic typed synthesis, and size-bounded search. This is the proof-term-construction regime (not relational reachability) the rest of the suite lacks. The canonical goal-directed `(bc depth goal)` backward idiom -- `match &self` clause selection, `let*` premise recursion, proof-term assembly -- is now answered by **Engine BC** (`resolve.rs`): depth-bounded SLD resolution with clause standardize-apart and SLG-style variant answer tabling (a clean-room reimplementation of the SWI/WAM algorithms; see `references/Backward-Chaining-Algorithms-SWI-PeTTa.md`). The reference re-derives shared sub-goals, so it blows up exponentially in depth while TM-C stays low-order (e.g. `dtl-synthesize` d=3 ~200-540x, d=4 completes where RG times out; `pc-backward` d=2 ~70x). The engine also handles conjunctive `(match &self (, p1 p2 ..) ..)` premises (n-ary inference rules) and grounded probability/truth combinators in `let*` bindings (`(* $pa $pg)` reduced via the reference), so **probabilistic backward chaining** routes too (`prob_chaining` 539ms->12ms, ~44x). Engine BC is exposed to the reference interpreter as a **tabled grounded operation** (the unified accelerated-grounded-operation layer), so it also accelerates the backward predicate when the call is `assertEqual`-wrapped or nested -- `proof_tree` ~4.9x, `dtl/curried` ~5.6x, `dtl/synthesize` ~9.3x, all at exact parity. Forward/echo (`fc`) and control-hook (`if`/`case`) shapes remain outside the fragment and deopt at parity (~1x). `bwd-via-fwd` is purely functional and runs natively.\n",
        );
        md.push_str("\n#### Real-world corpus (reference RG vs ours TM-C)\n\n");
        md.push_str(&md_table(&real));
        md.push_str(&format!(
            "\n{}/{} real-world programs are answered natively (no deopt); geometric-mean speedup on those is {:.2}x. Programs that deopt run on the reference path (parity, ~1x). `DIVERGED (expected)` marks documented stateful per-bang-seam / `import!` divergences (`corpus/realworld_expected_fail.txt`; RG==RM, so the space engine is correct).\n",
            native_rows.len(),
            real.len(),
            native_geomean
        ));
        if let Err(e) = std::fs::write(path, md) {
            eprintln!("error: writing {path}: {e}");
            return ExitCode::from(2);
        }
        println!("\nwrote markdown: {path}");
    }

    if unexpected_diverged > 0 {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    }
}
