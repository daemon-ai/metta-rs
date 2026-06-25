//! Phase 11 workload taxonomy: representative, scaled MeTTa programs spanning
//! the regimes the pipeline must serve, so the profiler can attribute cost per
//! workload class rather than on one slice. Each generator is a pure function of
//! a scale `n` and yields a [`SourceScenario`], so a profiling run is also a
//! correctness run (the same `run()` path).
//!
//! Classes:
//! - `recursion`   fine-grained symbolic structural recursion (Peano `count`).
//! - `arith`       control-flow + grounded arithmetic (`if`/`==`/`-` countdown).
//! - `relational`  KB `match` + a two-hop join over a chain of `n` edges.
//! - `bulk`        large load of `n` ground facts + one anchored lookup.
//! - `closure`     derivation that re-queries `&self` (closure-style recursion).

use crate::runner::SourceScenario;

/// A labeled workload class + scale, paired with its scenario.
pub struct Workload {
    pub class: &'static str,
    pub scale: u64,
    pub scenario: SourceScenario,
}

/// `(S (S ... Z))` with `depth` successors.
fn peano(depth: u64) -> String {
    let mut s = String::from("Z");
    for _ in 0..depth {
        s = format!("(S {s})");
    }
    s
}

/// Fine-grained symbolic structural recursion: `count` descends `n` successors,
/// rebuilding the numeral. No grounded ops -- pure rewrite/match work.
pub fn recursion(n: u64) -> SourceScenario {
    let src = format!(
        "(= (count Z) Z)\n(= (count (S $n)) (S (count $n)))\n!(count {})\n",
        peano(n)
    );
    SourceScenario {
        id: format!("tax.recursion.n{n}"),
        seed: 0,
        source: src,
        expected_count: Some(1),
        working_dir: None,
    }
}

/// Control-flow + grounded arithmetic: a countdown using `if`, `==`, `-` over a
/// grounded integer. Exercises the grounded-exec / interpreter control path.
pub fn arith(n: u64) -> SourceScenario {
    let src = format!(
        "(= (down $n) (if (== $n 0) done (down (- $n 1))))\n!(down {n})\n"
    );
    SourceScenario {
        id: format!("tax.arith.n{n}"),
        seed: 0,
        source: src,
        expected_count: Some(1),
        working_dir: None,
    }
}

/// Relational match + two-hop join over a chain of `n` edges
/// `(edge k k+1)`; the join `(, (edge $x $y) (edge $y $z))` yields `n-1` paths.
pub fn relational(n: u64) -> SourceScenario {
    let mut src = String::new();
    for i in 0..n {
        src.push_str(&format!("(edge n{i} n{})\n", i + 1));
    }
    src.push_str("!(match &self (, (edge $x $y) (edge $y $z)) (path $x $z))\n");
    let expected = if n >= 1 { (n - 1) as usize } else { 0 };
    SourceScenario {
        id: format!("tax.relational.n{n}"),
        seed: 0,
        source: src,
        expected_count: Some(expected),
        working_dir: None,
    }
}

/// Large load of `n` ground equation facts + one anchored lookup. Load- and
/// codec-dominated; the lookup keeps it a correctness check (exactly 1 result).
pub fn bulk(n: u64) -> SourceScenario {
    let mut src = String::new();
    for i in 0..n {
        src.push_str(&format!("(= (k s{i}) v{i})\n"));
    }
    src.push_str("!(k s0)\n");
    SourceScenario {
        id: format!("tax.bulk.n{n}"),
        seed: 0,
        source: src,
        expected_count: Some(if n > 0 { 1 } else { 0 }),
        working_dir: None,
    }
}

/// Closure-style derivation: `n` base `(edge ..)` facts plus a `step` rule that
/// queries `&self` for an edge, then a lookup that forces repeated matching.
pub fn closure(n: u64) -> SourceScenario {
    let mut src = String::new();
    for i in 0..n {
        src.push_str(&format!("(edge n{i} n{})\n", i + 1));
    }
    src.push_str("(= (succ $x) (match &self (edge $x $y) $y))\n");
    src.push_str("!(succ n0)\n");
    SourceScenario {
        id: format!("tax.closure.n{n}"),
        seed: 0,
        source: src,
        expected_count: Some(1),
        working_dir: None,
    }
}

/// Agent-memory / KB regime: `n` grounded-valued facts `(rec kI I)` -- each
/// carries a grounded integer, so it lands in the always-candidate dynamic class
/// -- plus a self-join probe. Because dynamic atoms cannot be byte-pruned, every
/// probe scans the whole dynamic set; the join issues `n` probes, so a naive
/// `single_query` re-decodes the dynamic class `O(n)` times (the cost the T3
/// dynamic-candidate cache removes). Distinct values keep the result a clean
/// `n` (each fact pairs only with itself) rather than a quadratic blow-up.
pub fn kb(n: u64) -> SourceScenario {
    let mut src = String::new();
    for i in 0..n {
        src.push_str(&format!("(rec k{i} {i})\n"));
    }
    src.push_str("!(match &self (, (rec $a $v) (rec $b $v)) (pair $a $b))\n");
    SourceScenario {
        id: format!("tax.kb.n{n}"),
        seed: 0,
        source: src,
        expected_count: Some(n as usize),
        working_dir: None,
    }
}

/// Build the full taxonomy at the given scales (recursion/arith use the small
/// scale set; relational/bulk/closure/kb use the large one).
pub fn taxonomy(small: &[u64], large: &[u64]) -> Vec<Workload> {
    let mut out = Vec::new();
    for &n in small {
        out.push(Workload { class: "recursion", scale: n, scenario: recursion(n) });
        out.push(Workload { class: "arith", scale: n, scenario: arith(n) });
    }
    for &n in large {
        out.push(Workload { class: "relational", scale: n, scenario: relational(n) });
        out.push(Workload { class: "bulk", scale: n, scenario: bulk(n) });
        out.push(Workload { class: "closure", scale: n, scenario: closure(n) });
    }
    // The dynamic-KB self-join is O(n^2) in `match_atoms` (an unprunable dynamic
    // class joined against itself), so it uses its own modest scales: large
    // enough to show the cache holding the codec/decode cost flat while the
    // match cost is Hyperon-side, small enough to keep the gate tractable.
    for &n in &[64u64, 128, 256] {
        out.push(Workload { class: "kb", scale: n, scenario: kb(n) });
    }
    out
}
