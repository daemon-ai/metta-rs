//! Real-world MeTTa workloads, vendored under `corpus/realworld/`.
//!
//! These are third-party programs (see `corpus/realworld/PROVENANCE.md`) that
//! passed the reference-interpreter gate (`corpus_gate`). They are loaded from
//! the version-controlled tree via the gate's `corpus-manifest.json`, so the
//! evaluation corpus does not depend on the untracked `references/` clones.
//!
//! Multi-file programs carry a `working_dir` so their `(import! ...)` of sibling
//! modules resolves against the vendored directory (the same mechanism the
//! reference interpreter uses, see [`crate::backend::Backend::build_metta_with_workdir`]).

use std::fs;
use std::path::{Path, PathBuf};

use serde::Deserialize;

use crate::runner::SourceScenario;

/// One program record from `corpus-manifest.json` (subset of fields we need).
#[derive(Debug, Clone, Deserialize)]
pub struct ManifestProgram {
    pub path: String,
    #[serde(default)]
    pub vendored: bool,
    #[serde(default)]
    pub working_dir: Option<String>,
    #[serde(default)]
    pub multi_file: bool,
    #[serde(default)]
    pub wall_us: u64,
    #[serde(default)]
    pub class: String,
}

#[derive(Debug, Clone, Deserialize)]
struct Manifest {
    programs: Vec<ManifestProgram>,
}

/// Locate the vendored corpus root, trying the workspace-root and crate-relative
/// locations (mirrors `corpus::regressions` path handling).
fn corpus_root() -> Option<PathBuf> {
    for candidate in ["corpus/realworld", "../../corpus/realworld"] {
        let p = Path::new(candidate);
        if p.is_dir() {
            return Some(p.to_path_buf());
        }
    }
    None
}

/// Read the vendored programs from the manifest. Returns an empty vector if the
/// corpus or manifest is missing (so tests skip rather than fail in trees that
/// have not vendored the corpus).
pub fn manifest_programs() -> Vec<ManifestProgram> {
    let Some(root) = corpus_root() else {
        return Vec::new();
    };
    let manifest_path = root.join("corpus-manifest.json");
    let Ok(text) = fs::read_to_string(&manifest_path) else {
        return Vec::new();
    };
    serde_json::from_str::<Manifest>(&text)
        .map(|m| m.programs)
        .unwrap_or_default()
}

/// Build a [`SourceScenario`] for a vendored program, wiring its `working_dir`
/// (for multi-file `import!` resolution) when present.
fn scenario_for(root: &Path, p: &ManifestProgram) -> Option<SourceScenario> {
    if !p.vendored {
        return None;
    }
    let file = root.join(&p.path);
    let source = fs::read_to_string(&file).ok()?;
    let id = format!(
        "realworld.{}",
        p.path
            .trim_start_matches("metta-examples/")
            .trim_end_matches(".metta")
            .replace('/', ".")
    );
    let mut scenario = SourceScenario::new(id, source);
    if let Some(wd) = &p.working_dir {
        scenario = scenario.with_working_dir(root.join(wd));
    }
    Some(scenario)
}

/// All vendored programs as scenarios (the full real-world corpus).
pub fn all() -> Vec<SourceScenario> {
    let Some(root) = corpus_root() else {
        return Vec::new();
    };
    manifest_programs()
        .iter()
        .filter_map(|p| scenario_for(&root, p))
        .collect()
}

/// The full corpus minus the multi-second programs (`wall_us > max_wall_us` on
/// the reference). Used by the standing full-corpus parity gate so that every
/// program it runs finishes well within a worker timeout: a Rust worker thread
/// cannot be killed, so a *timed-out* run keeps executing and allocating in the
/// background. Abandoning several heavy runs at once is what OOM-killed the test;
/// restricting to quick programs means nothing is ever abandoned. The excluded
/// heavy programs are covered by the `speedup --corpus all` bin (killable per
/// measurement) instead.
pub fn all_quick(max_wall_us: u64) -> Vec<SourceScenario> {
    let Some(root) = corpus_root() else {
        return Vec::new();
    };
    manifest_programs()
        .iter()
        .filter(|p| p.vendored && p.wall_us <= max_wall_us)
        .filter_map(|p| scenario_for(&root, p))
        .collect()
}

/// A curated set of the *heavy* real-world programs (multi-second on the
/// reference): the numeric-recursion class that dominates real-world runtime.
/// Used by the speedup benchmark to show both where native wins and where
/// programs still deopt to the reference (parity). Kept out of `representative`
/// (which caps wall time for the fast test/profile gates).
pub fn stress() -> Vec<SourceScenario> {
    const HEAVY: &[&str] = &[
        "metta-examples/perfect-numbers/basic.metta",
        "metta-examples/fizzbuzz/constructive.metta",
        "metta-examples/SICP_book/chapter_1_3.metta",
        "metta-examples/game_of_clue/game_of_clue.metta",
    ];
    let Some(root) = corpus_root() else {
        return Vec::new();
    };
    let progs = manifest_programs();
    HEAVY
        .iter()
        .filter_map(|rel| progs.iter().find(|p| p.path == *rel))
        .filter_map(|p| scenario_for(&root, p))
        .collect()
}

/// A fast, class-balanced representative subset for the standing differential
/// and profile gates: up to `per_class` of the fastest vendored programs per
/// primary class, excluding any whose reference wall time exceeds `max_wall_us`
/// (kept out of the debug-built test gate). At least one multi-file program is
/// always included so import resolution stays covered.
pub fn representative() -> Vec<SourceScenario> {
    const PER_CLASS: usize = 3;
    const MAX_WALL_US: u64 = 300_000;

    let Some(root) = corpus_root() else {
        return Vec::new();
    };
    let mut progs: Vec<ManifestProgram> = manifest_programs().into_iter().filter(|p| p.vendored).collect();
    progs.sort_by_key(|p| p.wall_us);

    let mut chosen: Vec<ManifestProgram> = Vec::new();
    let mut per_class: std::collections::HashMap<String, usize> = std::collections::HashMap::new();
    let mut have_multi = false;
    for p in &progs {
        if p.wall_us > MAX_WALL_US {
            continue;
        }
        let count = per_class.entry(p.class.clone()).or_default();
        if *count < PER_CLASS {
            *count += 1;
            if p.multi_file {
                have_multi = true;
            }
            chosen.push(p.clone());
        }
    }
    // Ensure at least one multi-file program is represented (import coverage).
    if !have_multi {
        if let Some(p) = progs.iter().find(|p| p.multi_file && p.wall_us <= MAX_WALL_US) {
            chosen.push(p.clone());
        }
    }

    chosen.sort_by(|a, b| a.path.cmp(&b.path));
    chosen.iter().filter_map(|p| scenario_for(&root, p)).collect()
}
