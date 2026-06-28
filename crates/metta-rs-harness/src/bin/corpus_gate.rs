//! Real-world MeTTa corpus gate.
//!
//! Gates cloned third-party `.metta` programs through the reference Hyperon
//! interpreter (`Backend::ReferenceGrounding` == `Metta::new`, full stdlib) and
//! keeps only the ones that evaluate cleanly. This is the data-grounded form of
//! "measure first": instead of guessing which language features dominate real
//! MeTTa, we run a real corpus and classify each program.
//!
//! Two modes:
//!
//!   corpus_gate --one <file> --out <json>   # run ONE file, write its result
//!   corpus_gate --roots a,b,c [--emit-json corpus-gate.json]   # orchestrate
//!
//! The orchestrator runs every file as a `--one` subprocess of this same binary
//! under a wall-clock timeout. Subprocess isolation is essential: the reference
//! interpreter can diverge (infinite loop -> timeout, killed) or hard-abort
//! (stack overflow on deep recursion -> the child dies without writing its
//! result, classified `abort`). `run()` already catches unwinding panics, so a
//! recoverable panic still produces a JSON result classified `panic`.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode, Stdio};
use std::time::{Duration, Instant};

use clap::Parser;
use metta_rs_harness::{run, Backend, SourceScenario};
use serde::{Deserialize, Serialize};

#[derive(Parser, Debug)]
#[command(about = "Gate real-world MeTTa programs through the reference interpreter")]
struct Args {
    /// Run a single file in-process and write its JSON result to `--out`.
    #[arg(long)]
    one: Option<String>,
    /// Output path for `--one` mode.
    #[arg(long)]
    out: Option<String>,
    /// Orchestrator mode: comma-separated root directories to walk for `*.metta`.
    #[arg(long, default_value = "references/metta-examples,references/metta-pln-experimental,references/MORK/kernel/resources")]
    roots: String,
    /// Substrings; any path containing one is skipped (e.g. Python-grounded).
    #[arg(long, default_value = "python_from_metta")]
    deny: String,
    /// Per-file wall-clock budget in seconds before a program is a `timeout`.
    #[arg(long, default_value_t = 10)]
    timeout_secs: u64,
    /// Write the full per-file result array to this path as JSON.
    #[arg(long)]
    emit_json: Option<String>,
    /// Characterize the PASS subset of a gate-json report: static feature scan +
    /// cost, rank features by frequency x cost, and (re)write the corpus manifest.
    #[arg(long)]
    characterize: Option<String>,
    /// Where to write the enriched manifest in `--characterize` mode.
    #[arg(long, default_value = "corpus/realworld/corpus-manifest.json")]
    manifest: String,
    /// Merge the newly characterized programs into the existing manifest instead
    /// of overwriting it. Existing records are preserved; records whose `source`
    /// matches a newly characterized program's `source` are replaced. Lets the
    /// `chaining/` rewrites be (re)characterized without re-gating the whole
    /// upstream corpus.
    #[arg(long, default_value_t = false)]
    merge: bool,
    /// Vendoring destination root in `--characterize` mode. Each MIT PASS program
    /// and its sibling `(import! ...)` closure is copied here (preserving paths).
    #[arg(long, default_value = "corpus/realworld")]
    dest: String,
}

/// Gate classification for one program. Stable strings; consumed by later steps.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
enum Status {
    /// Evaluated cleanly with at least one `!`-bang and no `(Error ...)`.
    Pass,
    /// Ran, but a result atom is `(Error ...)`.
    EvalError,
    /// `Metta::run` returned `Err` (parse or evaluation error).
    RunError,
    /// A recoverable panic was caught by the runner.
    Panic,
    /// Exceeded the wall-clock budget (killed).
    Timeout,
    /// The child died without writing a result (stack overflow / hard abort).
    Abort,
    /// Ran cleanly but has no `!`-bangs (a library/data file, not a workload).
    Empty,
}

impl Status {
    fn id(&self) -> &'static str {
        match self {
            Status::Pass => "pass",
            Status::EvalError => "eval_error",
            Status::RunError => "run_error",
            Status::Panic => "panic",
            Status::Timeout => "timeout",
            Status::Abort => "abort",
            Status::Empty => "empty",
        }
    }
}

/// One program's gate result.
#[derive(Debug, Clone, Serialize, Deserialize)]
struct FileResult {
    /// Path as given on the command line (relative to the run CWD).
    path: String,
    status: String,
    /// Number of `!`-bangs (static estimate; distinguishes library vs program).
    bangs: usize,
    /// Result-atom multiset size under the reference interpreter.
    result_count: usize,
    /// Wall microseconds for the in-process run (`--one` only; 0 for timeout/abort).
    wall_us: u64,
    /// Truncated error/diagnostic message, when relevant.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    error: Option<String>,
}

/// Estimate the number of top-level `!`-bangs. The dominant source form is
/// `!(expr)`; a leading `! (expr)` is rare. Comments (`;`) may inflate this, but
/// it is only used to separate library/data files (0 bangs) from programs.
fn count_bangs(source: &str) -> usize {
    source.matches("!(").count() + source.matches("! (").count()
}

fn truncate(msg: &str) -> String {
    let one_line: String = msg.split('\n').next().unwrap_or("").chars().take(200).collect();
    one_line
}

/// Run one file in-process under the reference interpreter and classify it.
fn gate_one(path: &str) -> FileResult {
    let source = match fs::read_to_string(path) {
        Ok(s) => s,
        Err(e) => {
            return FileResult {
                path: path.to_string(),
                status: Status::RunError.id().to_string(),
                bangs: 0,
                result_count: 0,
                wall_us: 0,
                error: Some(format!("read: {e}")),
            };
        }
    };
    let bangs = count_bangs(&source);
    // Resolve `(import! ...)` of sibling modules relative to the program's own
    // directory, so multi-file programs can be gated as their authors intended.
    let mut scenario = SourceScenario::new(format!("corpus.{path}"), source);
    if let Some(parent) = Path::new(path).parent() {
        if !parent.as_os_str().is_empty() {
            scenario = scenario.with_working_dir(parent);
        }
    }
    let rec = run(Backend::ReferenceGrounding, &scenario);

    let (status, error) = if let Some(err) = &rec.outcome.error {
        if err.starts_with("panic:") {
            (Status::Panic, Some(truncate(err)))
        } else {
            (Status::RunError, Some(truncate(err)))
        }
    } else if rec.outcome.results.iter().any(|r| is_error_atom(r)) {
        let first = rec
            .outcome
            .results
            .iter()
            .find(|r| is_error_atom(r))
            .cloned();
        (Status::EvalError, first.map(|s| truncate(&s)))
    } else if bangs == 0 {
        (Status::Empty, None)
    } else {
        (Status::Pass, None)
    };

    FileResult {
        path: path.to_string(),
        status: status.id().to_string(),
        bangs,
        result_count: rec.outcome.result_count(),
        wall_us: rec.metrics.wall_us,
        error,
    }
}

/// Whether a canonical result atom string represents a Hyperon `(Error ...)`.
fn is_error_atom(canonical: &str) -> bool {
    canonical.starts_with("(Error ") || canonical == "Error"
}

/// Recursively collect `*.metta` files under `root`, sorted for determinism.
fn collect_metta(root: &Path, deny: &[String], out: &mut Vec<PathBuf>) {
    let Ok(entries) = fs::read_dir(root) else {
        return;
    };
    let mut paths: Vec<PathBuf> = entries.flatten().map(|e| e.path()).collect();
    paths.sort();
    for path in paths {
        let as_str = path.to_string_lossy();
        if deny.iter().any(|d| !d.is_empty() && as_str.contains(d.as_str())) {
            continue;
        }
        if path.is_dir() {
            collect_metta(&path, deny, out);
        } else if path.extension().map_or(false, |e| e == "metta") {
            out.push(path);
        }
    }
}

/// Run `file` as a `--one` subprocess with a wall-clock timeout.
fn gate_subprocess(exe: &Path, file: &Path, timeout: Duration) -> FileResult {
    let path_str = file.to_string_lossy().to_string();
    let out_path = std::env::temp_dir().join(format!(
        "corpus_gate_{}_{}.json",
        std::process::id(),
        // A cheap unique-ish suffix from the path.
        path_str.bytes().fold(0u64, |a, b| a.wrapping_mul(31).wrapping_add(b as u64)),
    ));
    let _ = fs::remove_file(&out_path);

    let mut child = match Command::new(exe)
        .arg("--one")
        .arg(&path_str)
        .arg("--out")
        .arg(&out_path)
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .stdin(Stdio::null())
        .spawn()
    {
        Ok(c) => c,
        Err(e) => {
            return FileResult {
                path: path_str,
                status: Status::Abort.id().to_string(),
                bangs: 0,
                result_count: 0,
                wall_us: 0,
                error: Some(format!("spawn: {e}")),
            };
        }
    };

    let start = Instant::now();
    let timed_out = loop {
        match child.try_wait() {
            Ok(Some(_status)) => break false,
            Ok(None) => {
                if start.elapsed() >= timeout {
                    let _ = child.kill();
                    let _ = child.wait();
                    break true;
                }
                std::thread::sleep(Duration::from_millis(25));
            }
            Err(_) => break false,
        }
    };

    if timed_out {
        let _ = fs::remove_file(&out_path);
        return FileResult {
            path: path_str,
            status: Status::Timeout.id().to_string(),
            bangs: 0,
            result_count: 0,
            wall_us: timeout.as_micros() as u64,
            error: None,
        };
    }

    // The child exited; read its result. A missing/garbage file means it died
    // before writing (hard abort, e.g. stack overflow), not a clean classification.
    let result = match fs::read_to_string(&out_path) {
        Ok(s) => serde_json::from_str::<FileResult>(&s).ok(),
        Err(_) => None,
    };
    let _ = fs::remove_file(&out_path);
    result.unwrap_or_else(|| FileResult {
        path: path_str,
        status: Status::Abort.id().to_string(),
        bangs: 0,
        result_count: 0,
        wall_us: 0,
        error: Some("child exited without writing a result (hard abort)".to_string()),
    })
}

fn run_one_mode(file: &str, out: &str) -> ExitCode {
    let result = gate_one(file);
    match serde_json::to_string(&result) {
        Ok(json) => {
            if let Err(e) = fs::write(out, json) {
                eprintln!("error: writing {out}: {e}");
                return ExitCode::from(2);
            }
            ExitCode::SUCCESS
        }
        Err(e) => {
            eprintln!("error: serializing result: {e}");
            ExitCode::from(2)
        }
    }
}

fn print_summary(results: &[FileResult]) {
    let mut by_status: BTreeMap<&str, usize> = BTreeMap::new();
    for r in results {
        *by_status.entry(r.status.as_str()).or_default() += 1;
    }
    println!("\n=== corpus gate summary ({} files) ===", results.len());
    for (status, n) in &by_status {
        println!("  {status:<12} {n}");
    }
    let passes: Vec<&FileResult> = results.iter().filter(|r| r.status == "pass").collect();
    println!("\nPASS subset ({}):", passes.len());
    for r in &passes {
        println!(
            "  {:<70} bangs={:<3} results={:<5} {}us",
            r.path, r.bangs, r.result_count, r.wall_us
        );
    }
    // Show the non-pass programs grouped, so the corpus's failure modes are visible.
    for status in ["eval_error", "run_error", "panic", "timeout", "abort"] {
        let group: Vec<&FileResult> = results.iter().filter(|r| r.status == status).collect();
        if group.is_empty() {
            continue;
        }
        println!("\n{status} ({}):", group.len());
        for r in &group {
            let msg = r.error.as_deref().unwrap_or("");
            println!("  {:<70} {}", r.path, msg);
        }
    }
}

fn orchestrate(args: &Args) -> ExitCode {
    let exe = match std::env::current_exe() {
        Ok(p) => p,
        Err(e) => {
            eprintln!("error: current_exe: {e}");
            return ExitCode::from(2);
        }
    };
    let deny: Vec<String> = args.deny.split(',').map(|s| s.trim().to_string()).collect();
    let timeout = Duration::from_secs(args.timeout_secs.max(1));

    let mut files: Vec<PathBuf> = Vec::new();
    for root in args.roots.split(',').map(str::trim).filter(|s| !s.is_empty()) {
        let p = Path::new(root);
        if !p.exists() {
            eprintln!("warning: root not found, skipping: {root}");
            continue;
        }
        collect_metta(p, &deny, &mut files);
    }
    files.sort();
    files.dedup();

    if files.is_empty() {
        eprintln!("error: no .metta files found under roots: {}", args.roots);
        return ExitCode::from(2);
    }

    eprintln!("gating {} files (timeout {}s each)...", files.len(), args.timeout_secs);
    let mut results: Vec<FileResult> = Vec::with_capacity(files.len());
    for (i, file) in files.iter().enumerate() {
        let r = gate_subprocess(&exe, file, timeout);
        eprintln!("  [{:>4}/{}] {:<10} {}", i + 1, files.len(), r.status, r.path);
        results.push(r);
    }

    print_summary(&results);

    if let Some(path) = &args.emit_json {
        match serde_json::to_string_pretty(&results) {
            Ok(json) => {
                if let Err(e) = fs::write(path, json) {
                    eprintln!("error: writing {path}: {e}");
                    return ExitCode::from(2);
                }
                println!("\nwrote gate report: {path} ({} files)", results.len());
            }
            Err(e) => {
                eprintln!("error: serializing report: {e}");
                return ExitCode::from(2);
            }
        }
    }

    ExitCode::SUCCESS
}

// ---------------------------------------------------------------------------
// Characterization: static feature scan + cost ranking over the PASS subset.
// ---------------------------------------------------------------------------

/// Static feature flags detected in a program's source. Heuristic (token-level),
/// intended to bucket workloads and rank which language features dominate real
/// MeTTa, not to be a parser.
#[derive(Debug, Clone, Copy, Default, Serialize)]
struct Features {
    /// Grounded arithmetic/comparison on numbers (`+ - * / < > == ...`).
    arithmetic: bool,
    /// Control primitives that the deterministic native evaluator cannot run.
    control: bool,
    /// Explicit nondeterminism (`superpose`/`collapse`).
    nondet: bool,
    /// Space-relational querying (`match &self`, `get-atoms`, `,` conjunction).
    relational: bool,
    /// Mutable space effects (`add-atom`/`remove-atom`/state ops).
    stateful: bool,
    /// A defined head is called from the RHS of one of its own rules.
    recursion: bool,
    /// Type declarations / type-directed evaluation (`(: ...)`).
    types: bool,
    /// A bang produced more results than there were bangs (empirical multi-result).
    multi_result: bool,
}

fn contains_any(src: &str, needles: &[&str]) -> bool {
    needles.iter().any(|n| src.contains(n))
}

/// Extract `(head, rhs)` for each top-level-ish `(= lhs rhs)` rule via a balanced
/// paren scan. Used for recursion detection; approximate but robust to nesting.
fn extract_rules(src: &str) -> Vec<(String, String)> {
    let b = src.as_bytes();
    let mut out = Vec::new();
    let mut i = 0usize;
    while i + 2 <= b.len() {
        if b[i] == b'(' && b[i + 1] == b'=' && i + 2 < b.len() && matches!(b[i + 2], b' ' | b'\t' | b'\n' | b'(') {
            // Balanced scan from i.
            let mut depth = 0i32;
            let mut j = i;
            while j < b.len() {
                match b[j] {
                    b'(' => depth += 1,
                    b')' => {
                        depth -= 1;
                        if depth == 0 {
                            j += 1;
                            break;
                        }
                    }
                    _ => {}
                }
                j += 1;
            }
            let expr = &src[i..j.min(src.len())];
            if let Some((head, rhs)) = parse_eq(expr) {
                out.push((head, rhs));
            }
            i = j.max(i + 2);
        } else {
            i += 1;
        }
    }
    out
}

/// Split `(= LHS RHS)` into the LHS head symbol and the RHS substring.
fn parse_eq(expr: &str) -> Option<(String, String)> {
    let inner = expr.strip_prefix("(=")?.strip_suffix(')')?.trim_start();
    // inner = "LHS RHS"; LHS is either `(head ...)` or a bare symbol.
    let (lhs, rhs) = split_first_child(inner)?;
    let head = if let Some(stripped) = lhs.strip_prefix('(') {
        stripped
            .split(|c: char| c.is_whitespace() || c == ')')
            .find(|t| !t.is_empty())
            .unwrap_or("")
            .to_string()
    } else {
        lhs.trim().to_string()
    };
    if head.is_empty() {
        None
    } else {
        Some((head, rhs.to_string()))
    }
}

/// Split a string into its first balanced child expression and the remainder.
fn split_first_child(s: &str) -> Option<(&str, &str)> {
    let s = s.trim_start();
    let b = s.as_bytes();
    if b.is_empty() {
        return None;
    }
    if b[0] == b'(' {
        let mut depth = 0i32;
        for (k, &c) in b.iter().enumerate() {
            match c {
                b'(' => depth += 1,
                b')' => {
                    depth -= 1;
                    if depth == 0 {
                        return Some((&s[..=k], &s[k + 1..]));
                    }
                }
                _ => {}
            }
        }
        None
    } else {
        let end = s.find(char::is_whitespace).unwrap_or(s.len());
        Some((&s[..end], &s[end..]))
    }
}

/// Scan a program's source for feature flags.
fn scan_features(src: &str, bangs: usize, result_count: usize) -> Features {
    let mut f = Features {
        arithmetic: contains_any(
            src,
            &["(+ ", "(- ", "(* ", "(/ ", "(< ", "(> ", "(<= ", "(>= ", "(== ", "(% ", "(min ", "(max "],
        ),
        control: contains_any(src, &["(if ", "(case ", "(let ", "(let* ", "(function ", "(unify "]),
        nondet: contains_any(src, &["superpose", "collapse"]),
        relational: contains_any(src, &["match &self", "get-atoms", "(, ", "match &"]),
        stateful: contains_any(
            src,
            &["add-atom", "remove-atom", "new-state", "change-state", "get-state", "add-reduct"],
        ),
        recursion: false,
        types: src.contains("(: "),
        multi_result: result_count > bangs,
    };
    // Recursion: a head appears (as a call) in the RHS of one of its own rules.
    for (head, rhs) in extract_rules(src) {
        let call = format!("({head} ");
        let call0 = format!("({head})");
        if rhs.contains(&call) || rhs.contains(&call0) {
            f.recursion = true;
            break;
        }
    }
    f
}

/// Coarse primary class for bucketing representative workloads.
fn primary_class(f: &Features) -> &'static str {
    if f.stateful {
        "stateful"
    } else if f.relational {
        "relational"
    } else if f.arithmetic && f.recursion {
        "numeric-recursion"
    } else if f.arithmetic {
        "numeric"
    } else if f.nondet {
        "nondeterministic"
    } else if f.recursion {
        "symbolic-recursion"
    } else if f.control {
        "control"
    } else {
        "symbolic"
    }
}

/// A manifest program record (the enriched, authoritative form).
#[derive(Debug, Clone, Serialize)]
struct Program {
    path: String,
    origin: String,
    source: String,
    license: String,
    vendored: bool,
    /// Module-search dir (corpus-relative) the runner must use for `import!`;
    /// `None` when the program is single-file (no imports).
    #[serde(skip_serializing_if = "Option::is_none")]
    working_dir: Option<String>,
    /// Imported sibling files (corpus-relative) beyond the entry, if any.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    deps: Vec<String>,
    multi_file: bool,
    bangs: usize,
    result_count: usize,
    wall_us: u64,
    class: String,
    features: Features,
}

/// Parse the module-name argument of each `(import! <space> <module>)` form.
fn parse_imports(src: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut rest = src;
    while let Some(pos) = rest.find("(import!") {
        let after = &rest[pos + "(import!".len()..];
        // Tokens: <space> <module> ; take the second whitespace-delimited token.
        let toks: Vec<&str> = after
            .split(|c: char| c.is_whitespace() || c == ')')
            .filter(|t| !t.is_empty())
            .take(2)
            .collect();
        if toks.len() == 2 {
            out.push(toks[1].to_string());
        }
        rest = &after[..];
        // Advance past this occurrence.
        rest = &rest[1..];
    }
    out
}

/// Compute the transitive sibling-`.metta` import closure of an entry file.
/// Resolves `(import! _ name)` to `<dir>/name.metta` (Hyperon's
/// `SingleFileModuleFmt`). Skips namespaced (`a:b:c`) and missing targets, which
/// is exactly why those programs fail the gate and are not vendored.
fn import_closure(entry_origin: &str) -> Vec<String> {
    let mut seen: std::collections::HashSet<String> = std::collections::HashSet::new();
    let mut queue = vec![entry_origin.to_string()];
    let mut files = Vec::new();
    while let Some(f) = queue.pop() {
        if !seen.insert(f.clone()) {
            continue;
        }
        files.push(f.clone());
        let Ok(src) = fs::read_to_string(&f) else { continue };
        let dir = Path::new(&f).parent().map(|p| p.to_path_buf()).unwrap_or_default();
        for module in parse_imports(&src) {
            if module.contains(':') {
                continue; // namespaced package (e.g. PLN metta:common:Num)
            }
            let name = module.trim_end_matches(".metta");
            let cand = dir.join(format!("{name}.metta"));
            if cand.is_file() {
                queue.push(cand.to_string_lossy().to_string());
            }
        }
    }
    files.sort();
    files
}

/// Map an origin path under `references/<repo>/...` to its corpus-relative path.
fn corpus_rel(origin: &str) -> Option<String> {
    if let Some(rest) = origin.strip_prefix("references/metta-examples/") {
        Some(format!("metta-examples/{rest}"))
    } else if let Some(rest) = origin.strip_prefix("references/metta-pln-experimental/experimental/early-pln/") {
        Some(format!("pln-experimental/{rest}"))
    } else if let Some(rest) = origin.strip_prefix("corpus/realworld/chaining/") {
        // Authored-in-place clean-room rewrites (already inside the corpus).
        Some(format!("chaining/{rest}"))
    } else {
        None
    }
}

/// Map a gated origin path to (corpus-relative path, source id, license, vendored).
///
/// `corpus/realworld/chaining/` is the clean-room rewrite tree: original works
/// authored directly in the corpus (no third-party copy), tagged with the source
/// id `chaining-rewrite` and this tree's MIT license. They are `vendored: true`
/// (the harness loads them) but, being authored in place, are *not* copied from a
/// `references/` clone during characterization (see `characterize`).
fn classify_origin(origin: &str) -> Option<(String, &'static str, &'static str, bool)> {
    if let Some(rest) = origin.strip_prefix("references/metta-examples/") {
        Some((format!("metta-examples/{rest}"), "metta-examples", "MIT", true))
    } else if let Some(rest) = origin.strip_prefix("references/metta-pln-experimental/experimental/early-pln/") {
        Some((format!("pln-experimental/{rest}"), "pln-experimental", "AGPL-3.0", false))
    } else if let Some(rest) = origin.strip_prefix("corpus/realworld/chaining/") {
        Some((format!("chaining/{rest}"), "chaining-rewrite", "MIT", true))
    } else {
        None
    }
}

fn characterize(gate_json: &str, manifest_path: &str, dest: &str, merge: bool) -> ExitCode {
    let results: Vec<FileResult> = match fs::read_to_string(gate_json)
        .map_err(|e| e.to_string())
        .and_then(|s| serde_json::from_str(&s).map_err(|e| e.to_string()))
    {
        Ok(r) => r,
        Err(e) => {
            eprintln!("error: reading gate json {gate_json}: {e}");
            return ExitCode::from(2);
        }
    };

    let mut programs: Vec<Program> = Vec::new();
    let mut copied = 0usize;
    for r in &results {
        if r.status != "pass" {
            continue;
        }
        let Some((path, source, license, vendored)) = classify_origin(&r.path) else {
            continue;
        };
        // Scan the gated origin (the vendored copy, when present, is identical).
        let src = fs::read_to_string(&r.path).unwrap_or_default();
        let features = scan_features(&src, r.bangs, r.result_count);

        // Import closure: entry + sibling .metta deps (multi-file programs).
        let closure = import_closure(&r.path);
        let mut deps: Vec<String> = closure
            .iter()
            .filter(|f| f.as_str() != r.path.as_str())
            .filter_map(|f| corpus_rel(f))
            .collect();
        deps.sort();
        let multi_file = !deps.is_empty();
        let working_dir = if multi_file {
            Path::new(&path).parent().map(|p| p.to_string_lossy().to_string())
        } else {
            None
        };

        // Vendor the MIT closure (entry + deps) into `dest`, preserving paths.
        // Skip clean-room rewrites: they are authored directly in the corpus, so
        // there is no `references/` source to copy (and copying would alias onto
        // the file itself).
        if vendored && source != "chaining-rewrite" {
            for f in &closure {
                if let Some(rel) = corpus_rel(f) {
                    let to = Path::new(dest).join(&rel);
                    if let Some(parent) = to.parent() {
                        let _ = fs::create_dir_all(parent);
                    }
                    if fs::copy(f, &to).is_ok() {
                        copied += 1;
                    }
                }
            }
        }

        programs.push(Program {
            path,
            origin: r.path.clone(),
            source: source.to_string(),
            license: license.to_string(),
            vendored,
            working_dir,
            deps,
            multi_file,
            bangs: r.bangs,
            result_count: r.result_count,
            wall_us: r.wall_us,
            class: primary_class(&features).to_string(),
            features,
        });
    }
    programs.sort_by(|a, b| a.path.cmp(&b.path));
    eprintln!("vendored {copied} MIT file(s) (entries + import closures) into {dest}");

    print_characterization(&programs);
    if merge {
        write_manifest_merged(manifest_path, &programs)
    } else {
        write_manifest(manifest_path, &programs)
    }
}

/// Merge newly characterized `programs` into the existing manifest at `path`,
/// preserving every existing record except those whose `source` matches a source
/// present in `programs` (those are fully replaced by the fresh characterization).
/// Falls back to a fresh write if the manifest is missing or unparseable.
fn write_manifest_merged(path: &str, programs: &[Program]) -> ExitCode {
    let existing = match fs::read_to_string(path) {
        Ok(text) => serde_json::from_str::<serde_json::Value>(&text).ok(),
        Err(_) => None,
    };
    let Some(existing) = existing else {
        eprintln!("warning: no existing manifest to merge into; writing fresh");
        return write_manifest(path, programs);
    };

    // Sources being (re)written, so their stale records are dropped first.
    let new_sources: std::collections::HashSet<String> =
        programs.iter().map(|p| p.source.clone()).collect();

    let mut merged: Vec<serde_json::Value> = existing
        .get("programs")
        .and_then(|v| v.as_array())
        .cloned()
        .unwrap_or_default()
        .into_iter()
        .filter(|rec| {
            rec.get("source")
                .and_then(|s| s.as_str())
                .map(|s| !new_sources.contains(s))
                .unwrap_or(true)
        })
        .collect();

    for p in programs {
        match serde_json::to_value(p) {
            Ok(v) => merged.push(v),
            Err(e) => {
                eprintln!("error: serializing program {}: {e}", p.path);
                return ExitCode::from(2);
            }
        }
    }
    merged.sort_by(|a, b| {
        let pa = a.get("path").and_then(|v| v.as_str()).unwrap_or("");
        let pb = b.get("path").and_then(|v| v.as_str()).unwrap_or("");
        pa.cmp(pb)
    });

    // Preserve the existing top-level shape (schema/gate/sources), swap programs.
    let mut manifest = existing;
    // Ensure the chaining-rewrite source is recorded.
    if let Some(sources) = manifest.get_mut("sources").and_then(|v| v.as_array_mut()) {
        let has_chaining = sources
            .iter()
            .any(|s| s.get("id").and_then(|v| v.as_str()) == Some("chaining-rewrite"));
        if !has_chaining {
            sources.push(serde_json::json!({
                "id": "chaining-rewrite",
                "url": "corpus/realworld/chaining",
                "commit": "n/a (clean-room original works)",
                "license": "MIT",
                "vendored": true
            }));
        }
    }
    manifest["programs"] = serde_json::Value::Array(merged.clone());

    match serde_json::to_string_pretty(&manifest) {
        Ok(json) => {
            if let Err(e) = fs::write(path, json + "\n") {
                eprintln!("error: writing manifest {path}: {e}");
                return ExitCode::from(2);
            }
            println!("\nmerged manifest: {path} ({} programs total)", merged.len());
            ExitCode::SUCCESS
        }
        Err(e) => {
            eprintln!("error: serializing manifest: {e}");
            ExitCode::from(2)
        }
    }
}

/// Per-program table, feature frequency x cost ranking, and class histogram.
fn print_characterization(programs: &[Program]) {
    println!("\n=== per-program characterization ({} programs) ===", programs.len());
    println!(
        "{:<60} {:<18} {:>9} {:<24}",
        "path", "class", "wall_us", "features"
    );
    for p in programs {
        let mut tags = Vec::new();
        let f = &p.features;
        if f.arithmetic { tags.push("arith"); }
        if f.control { tags.push("ctrl"); }
        if f.nondet { tags.push("nondet"); }
        if f.relational { tags.push("rel"); }
        if f.stateful { tags.push("state"); }
        if f.recursion { tags.push("rec"); }
        if f.types { tags.push("types"); }
        if f.multi_result { tags.push("multi"); }
        if p.multi_file { tags.push("multifile"); }
        let short = p.path.replace("metta-examples/", "me/").replace("pln-experimental/", "pln/");
        println!("{:<60} {:<18} {:>9} {}", short, p.class, p.wall_us, tags.join(","));
    }

    // Feature ranking: frequency (program count) x cost (summed wall).
    let feats: [(&str, fn(&Features) -> bool); 8] = [
        ("arithmetic", |f| f.arithmetic),
        ("control", |f| f.control),
        ("recursion", |f| f.recursion),
        ("relational", |f| f.relational),
        ("nondet", |f| f.nondet),
        ("stateful", |f| f.stateful),
        ("types", |f| f.types),
        ("multi_result", |f| f.multi_result),
    ];
    let total: u64 = programs.iter().map(|p| p.wall_us).sum();
    println!("\n=== feature ranking (frequency x cost) ===");
    println!(
        "{:<14} {:>6} {:>7} {:>13} {:>8}",
        "feature", "count", "%progs", "total_wall_us", "%cost"
    );
    let mut rows: Vec<(String, usize, u64)> = feats
        .iter()
        .map(|(name, pred)| {
            let progs: Vec<&Program> = programs.iter().filter(|p| pred(&p.features)).collect();
            let wall: u64 = progs.iter().map(|p| p.wall_us).sum();
            (name.to_string(), progs.len(), wall)
        })
        .collect();
    // Rank by cost share, then count.
    rows.sort_by(|a, b| b.2.cmp(&a.2).then(b.1.cmp(&a.1)));
    let n = programs.len().max(1);
    for (name, count, wall) in &rows {
        println!(
            "{:<14} {:>6} {:>6.0}% {:>13} {:>7.0}%",
            name,
            count,
            100.0 * *count as f64 / n as f64,
            wall,
            if total > 0 { 100.0 * *wall as f64 / total as f64 } else { 0.0 },
        );
    }

    // Class histogram.
    let mut by_class: BTreeMap<&str, (usize, u64)> = BTreeMap::new();
    for p in programs {
        let e = by_class.entry(p.class.as_str()).or_default();
        e.0 += 1;
        e.1 += p.wall_us;
    }
    println!("\n=== primary class histogram ===");
    println!("{:<20} {:>6} {:>13}", "class", "count", "total_wall_us");
    let mut classes: Vec<_> = by_class.into_iter().collect();
    classes.sort_by(|a, b| b.1 .1.cmp(&a.1 .1));
    for (class, (count, wall)) in classes {
        println!("{class:<20} {count:>6} {wall:>13}");
    }
}

fn write_manifest(path: &str, programs: &[Program]) -> ExitCode {
    let manifest = serde_json::json!({
        "schema": "metta-rs realworld corpus v1",
        "gate": {
            "interpreter": "ReferenceGrounding (Metta::new + corelib/stdlib)",
            "criterion": "ran with >=1 bang, no (Error ...), no panic/timeout/abort"
        },
        "sources": [
            { "id": "metta-examples", "url": "https://github.com/trueagi-io/metta-examples", "commit": "125b9524e604dbfc1d52e7b22ac73a2dbdbcb71f", "license": "MIT", "vendored": true },
            { "id": "pln-experimental", "url": "https://github.com/trueagi-io/pln-experimental", "commit": "5291791005c44a3efeab93fe9ceb3b969eac96dc", "license": "AGPL-3.0", "vendored": false },
            { "id": "chaining-rewrite", "url": "corpus/realworld/chaining", "commit": "n/a (clean-room original works)", "license": "MIT", "vendored": true }
        ],
        "programs": programs,
    });
    match serde_json::to_string_pretty(&manifest) {
        Ok(json) => {
            if let Err(e) = fs::write(path, json + "\n") {
                eprintln!("error: writing manifest {path}: {e}");
                return ExitCode::from(2);
            }
            println!("\nwrote manifest: {path} ({} programs)", programs.len());
            ExitCode::SUCCESS
        }
        Err(e) => {
            eprintln!("error: serializing manifest: {e}");
            ExitCode::from(2)
        }
    }
}

fn main() -> ExitCode {
    let args = Args::parse();
    if let Some(gate_json) = &args.characterize {
        return characterize(gate_json, &args.manifest, &args.dest, args.merge);
    }
    if let Some(file) = &args.one {
        let out = match &args.out {
            Some(o) => o.clone(),
            None => {
                eprintln!("error: --one requires --out");
                return ExitCode::from(2);
            }
        };
        return run_one_mode(file, &out);
    }
    orchestrate(&args)
}
