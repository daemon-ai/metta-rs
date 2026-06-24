//! Built-in differential scenarios.
//!
//! These are pure first-order equation programs that reduce purely via Space
//! queries, so they exercise real evaluation identically under RG and RM without
//! depending on a loaded stdlib. Scenarios expected to diverge today (the
//! standard we have not yet met) are listed in `corpus/expected_fail.txt`.

use std::fs;
use std::path::Path;

use crate::runner::SourceScenario;

/// Default location of the imported Hyperon regression scripts.
pub const REGRESSIONS_DIR: &str = "corpus/hyperon_regressions";

/// Load every `*.metta` script under `dir` as a scenario (id = `regression.<stem>`).
/// Returns an empty vector if the directory is missing.
pub fn regressions(dir: impl AsRef<Path>) -> Vec<SourceScenario> {
    let mut out = Vec::new();
    let Ok(entries) = fs::read_dir(dir.as_ref()) else {
        return out;
    };
    let mut paths: Vec<_> = entries
        .flatten()
        .map(|e| e.path())
        .filter(|p| p.extension().map_or(false, |ext| ext == "metta"))
        .collect();
    paths.sort();
    for path in paths {
        if let Ok(source) = fs::read_to_string(&path) {
            let stem = path
                .file_stem()
                .and_then(|s| s.to_str())
                .unwrap_or("unknown");
            out.push(SourceScenario::new(format!("regression.{stem}"), source));
        }
    }
    out
}

/// Return the built-in symbolic-subset scenarios.
pub fn builtin() -> Vec<SourceScenario> {
    let mut scenarios = vec![
        SourceScenario::new("sym.identity", "(= (id $x) $x)\n!(id A)"),
        SourceScenario::new(
            "sym.const",
            "(= (k $x $y) $x)\n!(k A B)",
        ),
        SourceScenario::new(
            "sym.nondeterminism",
            "(= (choose) A)\n(= (choose) B)\n!(choose)",
        ),
        SourceScenario::new(
            "sym.chain",
            "(= (f $x) (g $x))\n(= (g $x) $x)\n!(f A)",
        ),
        SourceScenario::new(
            "sym.repeated-var",
            "(= (pair $x $x) (same $x))\n!(pair A A)",
        ),
        SourceScenario::new(
            "sym.no-match",
            "(= (h A) B)\n!(h C)",
        ),
        SourceScenario::new(
            "sym.recursion",
            "(= (count Z) Z)\n(= (count (S $n)) (S (count $n)))\n!(count (S (S Z)))",
        ),
        // Grounded primitives: exercises the grounded registry round-trip.
        SourceScenario::new(
            "gnd.value-eq",
            "(= (wrap $x) (wrapped $x))\n!(wrap 42)",
        ),
    ];
    scenarios.sort_by(|a, b| a.id.cmp(&b.id));
    scenarios
}
