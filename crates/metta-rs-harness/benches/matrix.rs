//! Benchmark matrix (criterion). Each group runs through the same harness
//! `run` path as the correctness suite, so a benchmark is also a correctness
//! check. Groups cover the design's space-micro, query-scaling, and
//! reducer-micro axes; list-regression and procedural-memory groups are stubbed
//! as the standard to fill in.
//!
//! Sizes are kept modest here for CI; the `bench_runner` binary drives the full
//! 10^3..10^7 sweep and emits machine-readable records.

use criterion::{black_box, criterion_group, criterion_main, Criterion};

use metta_rs_harness::runner::SourceScenario;
use metta_rs_harness::workload::{scenario, WorkloadSpec};
use metta_rs_harness::{run, Backend};

const BACKENDS: [Backend; 2] = [Backend::ReferenceGrounding, Backend::ReferenceMork];

/// `(S (S ... Z))` of depth `n`.
fn peano(n: usize) -> String {
    (0..n).fold("Z".to_string(), |a, _| format!("(S {a})"))
}

/// `(Cons 0 (Cons 1 ... Nil))` of length `n`.
fn num_list(n: usize) -> String {
    (0..n).rev().fold("Nil".to_string(), |a, i| format!("(Cons {i} {a})"))
}

fn space_micro(c: &mut Criterion) {
    let scn = SourceScenario::new("micro.identity", "(= (id $x) $x)\n!(id A)");
    let mut group = c.benchmark_group("space_micro");
    for backend in BACKENDS {
        group.bench_function(backend.id(), |b| b.iter(|| run(backend, &scn)));
    }
    group.finish();
}

fn query_scaling(c: &mut Criterion) {
    let mut group = c.benchmark_group("query_scaling");
    for n in [100u64, 1_000, 10_000] {
        let scn = scenario(&WorkloadSpec { atom_count: n, seed: 0 });
        for backend in BACKENDS {
            group.bench_function(format!("{}/n{n}", backend.id()), |b| {
                b.iter(|| run(backend, &scn))
            });
        }
    }
    group.finish();
}

fn reducer_micro(c: &mut Criterion) {
    let scn = SourceScenario::new(
        "reducer.recursion",
        "(= (count Z) Z)\n(= (count (S $n)) (S (count $n)))\n!(count (S (S (S Z))))",
    );
    let mut group = c.benchmark_group("reducer_micro");
    for backend in BACKENDS {
        group.bench_function(backend.id(), |b| b.iter(|| run(backend, &scn)));
    }
    group.finish();
}

/// Reduction-only timing (Phase 10.5): set up the `Metta` + compiled program
/// once per workload, then time the in-MORK reducer (`TM-C`) against the
/// reference interpreter on the same bang -- isolating reduction from `Metta`
/// construction, stdlib load, and parsing. Built only with the `reducer` feature
/// (the in-MORK path needs the kernel); a no-op otherwise.
fn reducer_hot(c: &mut Criterion) {
    #[cfg(feature = "reducer")]
    {
        use metta_rs_harness::reducer_drive::ReducerFixture;
        use metta_rs_harness::runner::load_for_bench;

        let count = "(= (count Z) Z)\n(= (count (S $n)) (S (count $n)))";
        let suml = "(= (mysum Nil) 0)\n(= (mysum (Cons $x $xs)) (+ $x (mysum $xs)))";
        let append = "(= (append Nil $ys) $ys)\n\
                      (= (append (Cons $x $xs) $ys) (Cons $x (append $xs $ys)))";

        let workloads: Vec<(String, String)> = vec![
            ("recursion/n16".into(), format!("{count}\n!(count {})", peano(16))),
            ("recursion/n64".into(), format!("{count}\n!(count {})", peano(64))),
            ("arith-sum/n16".into(), format!("{suml}\n!(mysum {})", num_list(16))),
            ("arith-sum/n64".into(), format!("{suml}\n!(mysum {})", num_list(64))),
            (
                "append/n16".into(),
                format!("{append}\n!(append {} {})", num_list(16), num_list(16)),
            ),
            ("branch".into(), "(= (choose) A)\n(= (choose) B)\n!(choose)".into()),
        ];

        let mut group = c.benchmark_group("reducer_hot");
        for (name, source) in &workloads {
            let metta = Backend::ReferenceMork.build_metta();
            let (equations, bangs) = load_for_bench(&metta, source);
            let fixture = ReducerFixture::new(&metta, &equations);
            let bang = bangs.into_iter().next().expect("a bang");
            // Sanity: this workload must actually reduce in-MORK (no deopt).
            assert!(fixture.reduce_in_mork(&bang), "{name} deopted; not a TM-C bench");

            group.bench_function(format!("{name}/TM-C"), |b| {
                b.iter(|| fixture.reduce_in_mork(black_box(&bang)))
            });
            group.bench_function(format!("{name}/ref"), |b| {
                b.iter(|| fixture.eval_reference(black_box(&bang)))
            });
        }
        group.finish();
    }
    #[cfg(not(feature = "reducer"))]
    {
        let _ = c;
    }
}

/// Cold timing: full `run()` (build + parse + compile + reduce) per iteration,
/// exposing the one-time compile/setup overhead the `hot` group excludes.
fn reducer_cold(c: &mut Criterion) {
    let scn = SourceScenario::new(
        "reducer.recursion",
        "(= (count Z) Z)\n(= (count (S $n)) (S (count $n)))\n!(count (S (S (S Z))))",
    );
    let mut group = c.benchmark_group("reducer_cold");
    for backend in [Backend::ReferenceGrounding, Backend::ReferenceMork, Backend::TieredCompiled] {
        group.bench_function(backend.id(), |b| b.iter(|| run(backend, &scn)));
    }
    group.finish();
}

criterion_group!(benches, space_micro, query_scaling, reducer_micro, reducer_hot, reducer_cold);
criterion_main!(benches);
