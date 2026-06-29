//! High-level facade: build a runner, then run a program (parse, load defs,
//! evaluate `!`-bangs via the tiered reducer). Backend-agnostic over the result
//! type (plain atom groups), so it carries no benchmark/harness types.

use std::path::Path;

use hyperon::metta::runner::modules::ModId;
use hyperon::metta::runner::{EnvBuilder, Metta};
use hyperon::metta::text::SExprParser;
use hyperon_atom::Atom;
use hyperon_space::DynSpace;
use metta_rs::MorkSpace;

use crate::reducer_drive::TieredReducer;

/// The outcome of running a program: one group of result atoms per `!`-bang (in
/// order), plus the first error if any bang (or parse) failed, and tiered-reducer
/// work counters.
#[derive(Debug, Default)]
pub struct ProgramRun {
    /// Result atoms per `!`-bang, in source order (up to the first error).
    pub groups: Vec<Vec<Atom>>,
    /// The first parse/evaluation error, if any.
    pub error: Option<String>,
    /// Number of `!`-bangs evaluated through the tiered reducer.
    pub reducer_steps: u64,
    /// Of those, how many deopted to the reference interpreter.
    pub deopts: u64,
}

/// Build a `Metta` runner: a `MorkSpace` top module (the accelerated/tiered
/// path) when `tiered`, else the default `GroundingSpace` (the reference oracle).
/// `workdir`, when set, is the module-search directory for `(import! ...)`.
pub fn build_metta(tiered: bool, workdir: Option<&Path>) -> Metta {
    let env = workdir.map(|dir| EnvBuilder::new().set_working_dir(Some(dir)));
    if tiered {
        let space: DynSpace = MorkSpace::standalone().into();
        Metta::new_with_stdlib_loader(None, Some(space), env)
    } else {
        Metta::new(env)
    }
}

/// Parse `source`, load its non-bang definitions into the top module space, and
/// evaluate each `!`-bang via a [`TieredReducer`] (mirrors the runner's two-token
/// `!` protocol: a lone `!` switches the next atom into interpret mode).
/// `compile_enabled` turns on the native/compiled tier (TM-C); when off (TM-F)
/// every bang deopts to the reference.
pub fn run_program(metta: &Metta, source: &str, compile_enabled: bool) -> ProgramRun {
    // Parse the whole script up front so the compiled program can be built from
    // all equations before any bang is evaluated.
    let mut atoms: Vec<Atom> = Vec::new();
    {
        let _t = metta_rs::counters::enter(metta_rs::counters::Phase::Parse);
        let tokenizer = metta.tokenizer().borrow();
        let mut parser = SExprParser::new(source);
        loop {
            match parser.parse(&tokenizer) {
                Ok(Some(atom)) => atoms.push(atom),
                Ok(None) => break,
                Err(err) => {
                    return ProgramRun { error: Some(err), ..Default::default() };
                }
            }
        }
    }

    let tiered = build_tiered(metta, compile_enabled, &atoms);

    let bang_symbol = Atom::sym("!");
    let mut run = ProgramRun::default();
    let mut interpret_next = false;
    for atom in atoms {
        if atom == bang_symbol {
            interpret_next = true;
        } else if interpret_next {
            interpret_next = false;
            run.reducer_steps += 1;
            let _t = metta_rs::counters::enter(metta_rs::counters::Phase::Reduce);
            let outcome = tiered.evaluate(atom);
            if outcome.deopted {
                run.deopts += 1;
            }
            match outcome.results {
                Ok(results) => run.groups.push(results),
                Err(err) => {
                    run.error = Some(err);
                    return run;
                }
            }
        } else {
            metta.module_space(ModId::TOP).borrow_mut().add(atom);
        }
    }
    run
}

/// Build the tiered reducer; under the `reducer` feature, the compiled (TM-C)
/// tier is built from the script's `(= lhs rhs)` equations.
#[cfg(feature = "reducer")]
fn build_tiered<'a>(metta: &'a Metta, compile_enabled: bool, atoms: &[Atom]) -> TieredReducer<'a> {
    if !compile_enabled {
        return TieredReducer::new(metta);
    }
    let equations = collect_equations(atoms);
    // Soundness: the compiled reducer only knows the user's equations. If a head
    // is *also* defined by the imported stdlib, the reference would reduce via
    // those extra rules too (a different result multiset), so do not compile --
    // deopt instead. The user defs are not added to the module space until after
    // this call, so a non-empty query here means stdlib already defines that head.
    if stdlib_defines_any_head(metta, &equations) {
        return TieredReducer::new(metta);
    }
    TieredReducer::with_compiled(metta, &equations)
}

#[cfg(not(feature = "reducer"))]
fn build_tiered<'a>(metta: &'a Metta, _compile_enabled: bool, _atoms: &[Atom]) -> TieredReducer<'a> {
    TieredReducer::new(metta)
}

/// Whether the (stdlib-only) module space already has a `(= lhs $X)` rule for any
/// of the user's equation LHSs.
#[cfg(feature = "reducer")]
fn stdlib_defines_any_head(metta: &Metta, equations: &[(Atom, Atom)]) -> bool {
    use hyperon_atom::VariableAtom;
    let space = metta.module_space(ModId::TOP);
    let eq = Atom::sym("=");
    equations.iter().any(|(lhs, _)| {
        let x = Atom::Variable(VariableAtom::new("__reduceX").make_unique());
        let query = Atom::expr([eq.clone(), lhs.clone(), x]);
        !space.borrow().query(&query).is_empty()
    })
}

/// Collect top-level `(= lhs rhs)` equations (skipping `!`-bang targets).
#[cfg(feature = "reducer")]
pub fn collect_equations(atoms: &[Atom]) -> Vec<(Atom, Atom)> {
    let eq = Atom::sym("=");
    let bang = Atom::sym("!");
    let mut out = Vec::new();
    let mut skip_next = false;
    for atom in atoms {
        if *atom == bang {
            skip_next = true;
            continue;
        }
        if skip_next {
            skip_next = false;
            continue;
        }
        if let Atom::Expression(e) = atom {
            let cs = e.children();
            if cs.len() == 3 && cs[0] == eq {
                out.push((cs[1].clone(), cs[2].clone()));
            }
        }
    }
    out
}

/// Self-describing snapshot headers, so [`MettaRunner::load_snapshot`] can detect
/// which format [`MettaRunner::save_snapshot`] wrote.
const SNAPSHOT_MAGIC_PATHS: &[u8] = b"MRKSNAP1-PATHS\n";
const SNAPSHOT_MAGIC_SEXPR: &[u8] = b"MRKSNAP1-SEXPR\n";

/// The on-disk format a snapshot used: the fast binary `.paths` trie dump, or the
/// portable s-expr text dump.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SnapshotFormat {
    /// Binary PathMap `.paths` trie snapshot (tiered MorkSpace, grounded-free).
    Paths,
    /// Portable s-expr text dump (any backend, grounded-safe).
    Sexpr,
}

impl SnapshotFormat {
    pub fn label(self) -> &'static str {
        match self {
            SnapshotFormat::Paths => "binary .paths",
            SnapshotFormat::Sexpr => "s-expr",
        }
    }
}

/// A high-level MeTTa runner over a fixed backend (tiered `MorkSpace`, or the
/// Hyperon `GroundingSpace` reference). Holds its own `Metta`, so definitions and
/// committed effects accumulate across `run_source` calls (REPL semantics).
pub struct MettaRunner {
    metta: Metta,
    tiered: bool,
    compile: bool,
}

impl MettaRunner {
    /// Accelerated runner: a `MorkSpace` top module with the compiled/native
    /// tier on (TM-C). `workdir` is the `(import! ...)` search directory.
    pub fn tiered(workdir: Option<&Path>) -> Self {
        Self { metta: build_metta(true, workdir), tiered: true, compile: true }
    }

    /// Reference runner: the unmodified Hyperon interpreter on a `GroundingSpace`
    /// (the correctness oracle). No acceleration.
    pub fn reference(workdir: Option<&Path>) -> Self {
        Self { metta: build_metta(false, workdir), tiered: false, compile: false }
    }

    /// Parse, load definitions, and evaluate each `!`-bang of `source`.
    pub fn run_source(&self, source: &str) -> ProgramRun {
        if self.tiered {
            run_program(&self.metta, source, self.compile)
        } else {
            // Reference path: drive the Hyperon interpreter directly (the RG oracle).
            match self.metta.run(SExprParser::new(source)) {
                Ok(groups) => ProgramRun { groups, ..Default::default() },
                Err(err) => ProgramRun { error: Some(err), ..Default::default() },
            }
        }
    }

    /// Read `path` and run its contents ([`Self::run_source`]).
    pub fn run_file(&self, path: &Path) -> std::io::Result<ProgramRun> {
        let source = std::fs::read_to_string(path)?;
        Ok(self.run_source(&source))
    }

    /// The underlying `Metta` runner (e.g. to inspect or persist its space).
    pub fn metta(&self) -> &Metta {
        &self.metta
    }

    /// Persist the top-module atomspace to `path` as one s-expr atom per line --
    /// a portable, human-readable snapshot (works for either backend). Grounded
    /// atoms are written via their `Display`; an opaque grounded atom whose
    /// `Display` does not re-parse will fail to [`Self::load_space`] (so the
    /// round-trip is sound-or-errors, never silently wrong). Returns the count.
    pub fn save_space(&self, path: &Path) -> std::io::Result<usize> {
        use std::io::Write;
        let mut file = std::io::BufWriter::new(std::fs::File::create(path)?);
        let count = self.write_space_sexpr(&mut file)?;
        file.flush()?;
        Ok(count)
    }

    /// Load an s-expr snapshot (from [`Self::save_space`]) into the top-module
    /// space: parse each atom with the runner's tokenizer and add it. An
    /// unparseable atom is an error. Returns the number of atoms added.
    pub fn load_space(&self, path: &Path) -> std::io::Result<usize> {
        let source = std::fs::read_to_string(path)?;
        self.add_sexpr_str(&source)
    }

    /// Save a snapshot, **preferring the fast binary `.paths` trie dump** (the
    /// tiered `MorkSpace`, grounded-free), and **falling back to the portable
    /// s-expr text dump** when the space has grounded atoms or is the reference
    /// (`GroundingSpace`) backend. The file is self-describing (a magic header),
    /// so [`Self::load_snapshot`] auto-detects the format. Returns which was used.
    pub fn save_snapshot(&self, path: &Path) -> std::io::Result<SnapshotFormat> {
        use std::io::Write;
        // Try the fast path: dump the TOP MorkSpace trie to a buffer (None if the
        // backend is not a MorkSpace, or the space declines because it holds
        // grounded atoms).
        let binary: Option<Vec<u8>> = self
            .with_top_mork(|mork| {
                let mut buf = Vec::new();
                mork.save_paths(&mut buf).ok().map(|()| buf)
            })
            .flatten();

        let mut file = std::io::BufWriter::new(std::fs::File::create(path)?);
        let format = match binary {
            Some(buf) => {
                file.write_all(SNAPSHOT_MAGIC_PATHS)?;
                file.write_all(&buf)?;
                SnapshotFormat::Paths
            }
            None => {
                file.write_all(SNAPSHOT_MAGIC_SEXPR)?;
                self.write_space_sexpr(&mut file)?;
                SnapshotFormat::Sexpr
            }
        };
        file.flush()?;
        Ok(format)
    }

    /// Load a snapshot written by [`Self::save_snapshot`], auto-detecting its
    /// format from the header. A binary `.paths` snapshot requires the tiered
    /// (`MorkSpace`) backend; a header-less file is treated as raw s-expr (so a
    /// hand-written `.metta` or a [`Self::save_space`] file also loads).
    pub fn load_snapshot(&self, path: &Path) -> std::io::Result<SnapshotFormat> {
        let bytes = std::fs::read(path)?;
        if let Some(rest) = bytes.strip_prefix(SNAPSHOT_MAGIC_PATHS) {
            match self.with_top_mork(|mork| mork.load_paths(rest).map_err(|e| e.to_string())) {
                Some(Ok(())) => Ok(SnapshotFormat::Paths),
                Some(Err(e)) => Err(std::io::Error::new(std::io::ErrorKind::InvalidData, e)),
                None => Err(std::io::Error::new(
                    std::io::ErrorKind::Unsupported,
                    "binary .paths snapshot requires the tiered (MorkSpace) backend; \
                     re-run without --reference",
                )),
            }
        } else {
            let rest = bytes.strip_prefix(SNAPSHOT_MAGIC_SEXPR).unwrap_or(&bytes);
            let source = std::str::from_utf8(rest)
                .map_err(|e| std::io::Error::new(std::io::ErrorKind::InvalidData, e))?;
            self.add_sexpr_str(source)?;
            Ok(SnapshotFormat::Sexpr)
        }
    }

    /// Write the top-module atomspace as one s-expr atom per line to `w`.
    fn write_space_sexpr<W: std::io::Write>(&self, w: &mut W) -> std::io::Result<usize> {
        use std::borrow::Cow;
        let space = self.metta.module_space(ModId::TOP);
        let mut count = 0usize;
        let mut io_err: Option<std::io::Error> = None;
        let _ = space.borrow().visit(&mut |atom: Cow<Atom>| {
            if io_err.is_some() {
                return;
            }
            match writeln!(w, "{}", atom.as_ref()) {
                Ok(()) => count += 1,
                Err(e) => io_err = Some(e),
            }
        });
        match io_err {
            Some(e) => Err(e),
            None => Ok(count),
        }
    }

    /// Parse `source` as s-expr atoms and add each to the top-module space.
    fn add_sexpr_str(&self, source: &str) -> std::io::Result<usize> {
        let space = self.metta.module_space(ModId::TOP);
        let tokenizer = self.metta.tokenizer().borrow();
        let mut parser = SExprParser::new(source);
        let mut count = 0usize;
        loop {
            match parser.parse(&tokenizer) {
                Ok(Some(atom)) => {
                    space.borrow_mut().add(atom);
                    count += 1;
                }
                Ok(None) => break,
                Err(err) => {
                    return Err(std::io::Error::new(std::io::ErrorKind::InvalidData, err));
                }
            }
        }
        Ok(count)
    }

    /// Run `f` with the TOP module's backing `MorkSpace` (the tiered backend), or
    /// `None` for the reference (`GroundingSpace`) backend. The TOP space is a
    /// `ModuleSpace` whose `main` is the `MorkSpace`, so we downcast through both.
    fn with_top_mork<R>(&self, f: impl FnOnce(&MorkSpace) -> R) -> Option<R> {
        use hyperon::space::module::ModuleSpace;
        let top = self.metta.module_space(ModId::TOP);
        let top_ref = top.borrow();
        let module = top_ref.as_any().downcast_ref::<ModuleSpace>()?;
        let main = module.main();
        let main_ref = main.borrow();
        let mork = main_ref.as_any().downcast_ref::<MorkSpace>()?;
        Some(f(mork))
    }
}
