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

criterion_group!(benches, space_micro, query_scaling, reducer_micro, reducer_cold);
criterion_main!(benches);
