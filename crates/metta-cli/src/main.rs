//! `metta` -- run MeTTa programs with the metta-rs accelerated evaluator.
//!
//! - `metta <file.metta>` executes a file and prints each `!`-bang's results.
//! - `metta` (no file) starts an interactive REPL (`:save`/`:load` to snapshot).
//! - `--reference` uses the unmodified Hyperon interpreter (the oracle) instead
//!   of the accelerated `MorkSpace` tier -- useful for A/B-checking results.
//! - `--load`/`--save` persist the atomspace (s-expr snapshot) around the run.

use std::path::{Path, PathBuf};
use std::process::ExitCode;

use clap::Parser;
use metta_rs_runner::{MettaRunner, ProgramRun};
use rustyline::error::ReadlineError;
use rustyline::DefaultEditor;

#[derive(Parser)]
#[command(name = "metta", version, about = "Run MeTTa with the metta-rs accelerated evaluator")]
struct Args {
    /// `.metta` file to execute. Without a file, starts an interactive REPL.
    file: Option<PathBuf>,

    /// Use the Hyperon reference interpreter (GroundingSpace) instead of the
    /// accelerated MorkSpace tier (for A/B-checking results).
    #[arg(long)]
    reference: bool,

    /// `(import! ...)` search directory. Defaults to the file's parent (file
    /// mode) or the current directory (REPL).
    #[arg(short = 'I', long = "include-path", value_name = "DIR")]
    include_path: Option<PathBuf>,

    /// Load an atomspace snapshot (written by `--save`) into `&self` *before*
    /// running.
    #[arg(long, value_name = "FILE")]
    load: Option<PathBuf>,

    /// Save the `&self` atomspace to FILE (an s-expr snapshot) *after* running.
    #[arg(long, value_name = "FILE")]
    save: Option<PathBuf>,

    /// Load a snapshot into `&self` *before* running, preferring the fast binary
    /// `.paths` format (auto-detected; falls back to s-expr). Faster than
    /// `--load` for large grounded-free knowledge bases.
    #[arg(long, value_name = "FILE")]
    load_paths: Option<PathBuf>,

    /// Save a snapshot *after* running, preferring the fast binary `.paths` format
    /// (falls back to s-expr if the space has grounded atoms or `--reference`).
    #[arg(long, value_name = "FILE")]
    save_paths: Option<PathBuf>,
}

fn make_runner(reference: bool, workdir: Option<&Path>) -> MettaRunner {
    if reference {
        MettaRunner::reference(workdir)
    } else {
        MettaRunner::tiered(workdir)
    }
}

/// Print each bang's result group as a bracketed list; return `false` on error.
fn print_run(run: &ProgramRun) -> bool {
    for group in &run.groups {
        let rendered: Vec<String> = group.iter().map(|a| a.to_string()).collect();
        println!("[{}]", rendered.join(", "));
    }
    if let Some(err) = &run.error {
        eprintln!("error: {err}");
        return false;
    }
    true
}

fn main() -> ExitCode {
    if real_main() {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}

fn real_main() -> bool {
    let args = Args::parse();

    // Module-search dir: explicit --include-path wins; else the file's parent
    // (so `(import! &self sibling)` resolves next to the program); else CWD.
    let workdir: Option<PathBuf> = args.include_path.clone().or_else(|| {
        args.file.as_ref().and_then(|f| f.parent()).map(Path::to_path_buf)
    });

    let runner = make_runner(args.reference, workdir.as_deref());

    if let Some(path) = &args.load_paths {
        match runner.load_snapshot(path) {
            Ok(fmt) => eprintln!("loaded {} snapshot from {}", fmt.label(), path.display()),
            Err(err) => {
                eprintln!("error loading {}: {err}", path.display());
                return false;
            }
        }
    }
    if let Some(path) = &args.load {
        match runner.load_space(path) {
            Ok(n) => eprintln!("loaded {n} atoms from {}", path.display()),
            Err(err) => {
                eprintln!("error loading {}: {err}", path.display());
                return false;
            }
        }
    }

    let ok = match &args.file {
        Some(file) => match runner.run_file(file) {
            Ok(run) => print_run(&run),
            Err(err) => {
                eprintln!("error reading {}: {err}", file.display());
                false
            }
        },
        None => {
            repl(&runner);
            true
        }
    };

    if ok {
        if let Some(path) = &args.save {
            match runner.save_space(path) {
                Ok(n) => eprintln!("saved {n} atoms to {}", path.display()),
                Err(err) => {
                    eprintln!("error saving {}: {err}", path.display());
                    return false;
                }
            }
        }
        if let Some(path) = &args.save_paths {
            match runner.save_snapshot(path) {
                Ok(fmt) => eprintln!("saved {} snapshot to {}", fmt.label(), path.display()),
                Err(err) => {
                    eprintln!("error saving {}: {err}", path.display());
                    return false;
                }
            }
        }
    }
    ok
}

/// Interactive REPL: read a form (continuing across lines until parentheses
/// balance), evaluate it against the persistent runner, print results.
/// `:save <path>` / `:load <path>` snapshot the atomspace. Ctrl-C cancels the
/// current input; Ctrl-D exits.
fn repl(runner: &MettaRunner) {
    let banner = if cfg!(feature = "reducer") {
        "metta-rs (accelerated)"
    } else {
        "metta-rs (reference)"
    };
    println!("{banner} REPL -- :save/:load to snapshot, Ctrl-D to exit.");
    let mut rl = match DefaultEditor::new() {
        Ok(rl) => rl,
        Err(err) => {
            eprintln!("failed to start REPL: {err}");
            return;
        }
    };
    loop {
        let mut buf = String::new();
        let mut prompt = "metta> ";
        let form = loop {
            match rl.readline(prompt) {
                Ok(line) => {
                    let trimmed = line.trim();
                    // Meta-command on a fresh prompt (e.g. `:save snap.metta`).
                    if buf.is_empty() && trimmed.starts_with(':') {
                        let _ = rl.add_history_entry(trimmed);
                        repl_meta(runner, trimmed);
                        break None;
                    }
                    buf.push_str(&line);
                    buf.push('\n');
                    if parens_balanced(&buf) {
                        break Some(std::mem::take(&mut buf));
                    }
                    prompt = "  ...> ";
                }
                // Ctrl-C: abandon the in-progress form and re-prompt.
                Err(ReadlineError::Interrupted) => break None,
                // Ctrl-D: exit.
                Err(ReadlineError::Eof) => return,
                Err(err) => {
                    eprintln!("error: {err}");
                    return;
                }
            }
        };
        let Some(form) = form else { continue };
        if form.trim().is_empty() {
            continue;
        }
        let _ = rl.add_history_entry(form.trim());
        print_run(&runner.run_source(&form));
    }
}

/// Handle a REPL `:command` line.
fn repl_meta(runner: &MettaRunner, line: &str) {
    let mut it = line.trim_start_matches(':').split_whitespace();
    match (it.next(), it.next()) {
        (Some("save"), Some(path)) => match runner.save_space(Path::new(path)) {
            Ok(n) => println!("saved {n} atoms to {path}"),
            Err(err) => eprintln!("error: {err}"),
        },
        (Some("load"), Some(path)) => match runner.load_space(Path::new(path)) {
            Ok(n) => println!("loaded {n} atoms from {path}"),
            Err(err) => eprintln!("error: {err}"),
        },
        (Some("save-paths"), Some(path)) => match runner.save_snapshot(Path::new(path)) {
            Ok(fmt) => println!("saved {} snapshot to {path}", fmt.label()),
            Err(err) => eprintln!("error: {err}"),
        },
        (Some("load-paths"), Some(path)) => match runner.load_snapshot(Path::new(path)) {
            Ok(fmt) => println!("loaded {} snapshot from {path}", fmt.label()),
            Err(err) => eprintln!("error: {err}"),
        },
        _ => eprintln!(
            "commands: :save <path> | :load <path> | :save-paths <path> | :load-paths <path>"
        ),
    }
}

/// Whether `s` has no unclosed `(` (string literals ignored), so a REPL form is
/// complete and ready to evaluate.
fn parens_balanced(s: &str) -> bool {
    let mut depth: i32 = 0;
    let mut in_str = false;
    let mut escaped = false;
    for c in s.chars() {
        if in_str {
            match c {
                _ if escaped => escaped = false,
                '\\' => escaped = true,
                '"' => in_str = false,
                _ => {}
            }
            continue;
        }
        match c {
            '"' => in_str = true,
            '(' => depth += 1,
            ')' => depth -= 1,
            _ => {}
        }
    }
    depth <= 0
}
