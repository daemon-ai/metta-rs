//! Classification and reporting: turn divergences and an `expected_fail` set
//! into pass / xfail / regression, and fit simple latency scaling slopes.

use std::collections::HashSet;

use crate::oracle::Divergence;

/// Outcome class for one differential comparison.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Classification {
    /// Parity (no divergence).
    Pass,
    /// Diverged, but the scenario is a known-unmet standard (expected red).
    Xfail,
    /// Diverged and was NOT expected to: a real regression.
    Regression,
}

/// Classify a comparison result against the `expected_fail` set of scenario ids.
pub fn classify(
    scenario_id: &str,
    divergences: &[Divergence],
    expected_fail: &HashSet<String>,
) -> Classification {
    if divergences.is_empty() {
        Classification::Pass
    } else if expected_fail.contains(scenario_id) {
        Classification::Xfail
    } else {
        Classification::Regression
    }
}

/// Parse an `expected_fail` file: one scenario id per line, `#` comments.
pub fn parse_expected_fail(contents: &str) -> HashSet<String> {
    contents
        .lines()
        .map(|l| l.trim())
        .filter(|l| !l.is_empty() && !l.starts_with('#'))
        .map(|l| l.to_string())
        .collect()
}

/// Percentile (0.0..=1.0) of a slice of samples using nearest-rank. Returns 0 for
/// an empty slice. Does not require the input to be pre-sorted.
pub fn percentile(samples: &[u64], p: f64) -> u64 {
    if samples.is_empty() {
        return 0;
    }
    let mut sorted = samples.to_vec();
    sorted.sort_unstable();
    let rank = (p.clamp(0.0, 1.0) * (sorted.len() - 1) as f64).round() as usize;
    sorted[rank]
}

/// Whether `current` is within budget of `baseline`: `current <= baseline * (1 + tol)`.
/// A non-positive or non-finite `baseline` is treated as "no budget" (always
/// passes), so first-seen cells never spuriously regress.
pub fn within_budget(baseline: f64, current: f64, tol: f64) -> bool {
    if baseline <= 0.0 || !baseline.is_finite() {
        return true;
    }
    current <= baseline * (1.0 + tol)
}

/// Least-squares slope of log(latency) vs log(n): the scaling exponent beta in
/// `latency ~ a * n^beta`. Needs at least two distinct sizes.
pub fn fit_scaling_exponent(samples: &[(f64, f64)]) -> Option<f64> {
    let points: Vec<(f64, f64)> = samples
        .iter()
        .filter(|(n, t)| *n > 0.0 && *t > 0.0)
        .map(|(n, t)| (n.ln(), t.ln()))
        .collect();
    if points.len() < 2 {
        return None;
    }
    let m = points.len() as f64;
    let sx: f64 = points.iter().map(|(x, _)| x).sum();
    let sy: f64 = points.iter().map(|(_, y)| y).sum();
    let sxx: f64 = points.iter().map(|(x, _)| x * x).sum();
    let sxy: f64 = points.iter().map(|(x, y)| x * y).sum();
    let denom = m * sxx - sx * sx;
    if denom.abs() < f64::EPSILON {
        return None;
    }
    Some((m * sxy - sx * sy) / denom)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn classifies_expected_fail() {
        let mut ef = HashSet::new();
        ef.insert("known.red".to_string());
        let div = vec![Divergence::ErrorClass { a: None, b: Some("x".into()) }];
        assert_eq!(classify("known.red", &div, &ef), Classification::Xfail);
        assert_eq!(classify("other", &div, &ef), Classification::Regression);
        assert_eq!(classify("other", &[], &ef), Classification::Pass);
    }

    #[test]
    fn linear_slope_is_about_one() {
        let samples = vec![(10.0, 10.0), (100.0, 100.0), (1000.0, 1000.0)];
        let beta = fit_scaling_exponent(&samples).unwrap();
        assert!((beta - 1.0).abs() < 1e-6);
    }

    #[test]
    fn budget_tolerates_within_band_and_flags_excess() {
        assert!(within_budget(100.0, 120.0, 0.25)); // +20% within 25% tol
        assert!(!within_budget(100.0, 130.0, 0.25)); // +30% exceeds 25% tol
        assert!(within_budget(0.0, 999.0, 0.25)); // no baseline => pass
    }
}
