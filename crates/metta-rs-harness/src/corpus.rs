//! Built-in differential scenarios.
//!
//! These are pure first-order equation programs that reduce purely via Space
//! queries, so they exercise real evaluation identically under RG and RM without
//! depending on a loaded stdlib. Scenarios expected to diverge today (the
//! standard we have not yet met) are listed in `corpus/expected_fail.txt`.

use crate::runner::SourceScenario;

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
