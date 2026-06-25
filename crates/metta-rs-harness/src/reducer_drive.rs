//! Reducer driving for the tiered backends (`TM-F`/`TM-C`), Phase 10.1.
//!
//! These are the runner-coupled reducer implementations: they need the
//! `hyperon` runner (for single-expression evaluation), so they live in the
//! harness rather than in `metta-rs` (which holds only the reducer traits).
//!
//! - [`ReferenceReducer`] is the oracle: it evaluates one expression exactly as
//!   `Metta::run` would for a `!`-bang, via `Metta::evaluate_atom`.
//! - [`TieredReducer`] composes the compiled path ([`metta_rs::reducer::MorkReducer`],
//!   which always deopts in 10.1) with the reference path and owns the deopt
//!   handoff, recording whether a deopt occurred.

use hyperon::metta::runner::Metta;
use hyperon_atom::Atom;
use metta_rs::reducer::{
    Budget, DeoptReason, EvalStep, EvaluationContext, MeTTaReducer, MorkReducer,
};
#[cfg(feature = "reducer")]
use hyperon::metta::runner::modules::ModId;
#[cfg(feature = "reducer")]
use hyperon::metta::UNIT_ATOM;
#[cfg(feature = "reducer")]
use hyperon_space::{DynSpace, SpaceMut};
#[cfg(feature = "reducer")]
use metta_rs::compile::{MorkProgram, ReduceOutcome};
#[cfg(feature = "reducer")]
use metta_rs::eval::{NativeEvaluator, NativeOutcome};
#[cfg(feature = "reducer")]
use metta_rs::reducer::{HostCall, HostOutcome, SpaceOp};
#[cfg(feature = "reducer")]
use std::time::{Duration, Instant};

/// Cost-aware tier policy (T0): never attempt in-MORK reduction of a
/// structurally recursive program on an input deeper than this. Fine-grained
/// recursion is 27-440x slower in-MORK (Sec 13.2); since there is no measured
/// fine-grained in-MORK win, pre-empting it is essentially free.
///
/// Chosen above the deepest in-MORK-friendly corpus descent input (depth 5,
/// `gnd.sum-list`) and below where the recursion blow-up bites (depth ~9,
/// recursion n=8 already ~300 ms); the deadline backstop covers the gap.
#[cfg(feature = "reducer")]
const GATE_MAX_DEPTH: usize = 8;

/// Wall-clock backstop for any heavy shape the static depth gate does not catch
/// (e.g. a shallow but explosively nondeterministic program). The depth gate is
/// the primary mechanism; this is a coarse "clearly broken" cutoff, so it is
/// deliberately generous -- legitimate in-MORK descent is sub-millisecond in
/// release and well under a second in debug, so 10s only ever trips on a true
/// blow-up, never on correct work.
#[cfg(feature = "reducer")]
const GATE_DEADLINE: Duration = Duration::from_secs(10);

/// Maximum expression nesting depth of `atom` (leaves are depth 0).
#[cfg(feature = "reducer")]
fn atom_depth(atom: &Atom) -> usize {
    match atom {
        Atom::Expression(e) => 1 + e.children().iter().map(atom_depth).max().unwrap_or(0),
        _ => 0,
    }
}

/// The host policy for in-MORK grounded ops (Phase 10.4): execute pure ops
/// (arithmetic/comparison/bool) directly, defer `add-atom`/`remove-atom` on
/// `&self` as a `SpaceDelta`, and deopt everything else (space queries, IO,
/// unknown groundeds) so their effects only ever happen once, in the reference.
#[cfg(feature = "reducer")]
struct StdHost {
    space: DynSpace,
}

#[cfg(feature = "reducer")]
impl HostCall for StdHost {
    fn call(&self, op: &Atom, args: &[Atom]) -> HostOutcome {
        // Effectful space writes targeting `&self` -> deferred delta + unit.
        let name = op.to_string();
        if (name == "add-atom" || name == "remove-atom") && targets_self(args, &self.space) {
            let atom = args[1].clone();
            let space_op = if name == "add-atom" {
                SpaceOp::Add(atom)
            } else {
                SpaceOp::Remove(atom)
            };
            return HostOutcome::Effect { delta: vec![space_op], result: vec![UNIT_ATOM] };
        }
        // Pure ops (side-effect-free, over Number/Bool): execute in-MORK.
        if is_pure_op(op) {
            if let Atom::Grounded(g) = op {
                if let Some(exec) = g.as_grounded().as_execute() {
                    return match exec.execute(args) {
                        Ok(results) => HostOutcome::Pure(results),
                        Err(hyperon_atom::ExecError::NoReduce)
                        | Err(hyperon_atom::ExecError::IncorrectArgument) => HostOutcome::NoReduce,
                        Err(hyperon_atom::ExecError::Runtime(_)) => HostOutcome::Deopt,
                    };
                }
            }
        }
        HostOutcome::Deopt
    }
}

/// Whether `args` is `(<space> <atom>)` with a space first argument. The only
/// `DynSpace` literal that reaches a grounded op during in-MORK reduction is
/// `&self` (spaces produced by ops -- `new-space` etc. -- deopt before this), so
/// a `DynSpace` first arg is the module space; the delta is committed there. A
/// space-identity mismatch (`&self` may be the inner space while the module
/// space is its `ModuleSpace` wrapper) is thus avoided.
#[cfg(feature = "reducer")]
fn targets_self(args: &[Atom], _space: &DynSpace) -> bool {
    args.len() == 2 && args.first().and_then(Atom::as_gnd::<DynSpace>).is_some()
}

/// Whether `op` is a pure grounded op: its type is `(-> T1..Tn)` over only
/// `Number`/`Bool`. Side-effect-free and space-independent, so safe to execute
/// in-MORK and to re-execute across a deopt.
#[cfg(feature = "reducer")]
fn is_pure_op(op: &Atom) -> bool {
    if let Atom::Grounded(g) = op {
        if let Atom::Expression(e) = g.as_grounded().type_() {
            let cs = e.children();
            if cs.len() >= 2 && matches!(&cs[0], Atom::Symbol(s) if s.name() == "->") {
                return cs[1..]
                    .iter()
                    .all(|a| matches!(a, Atom::Symbol(s) if matches!(s.name(), "Number" | "Bool")));
            }
        }
    }
    false
}

/// The set of symbol heads the stdlib reduces via `(= (head ...) _)` rules,
/// harvested from the module space *before* the user's defs are added (so it is
/// stdlib-only). The native evaluator (T4) does not model these stdlib functions
/// (`let`/`case`/`match`/`superpose`/...), so it must deopt when it meets one at
/// a redex rather than mistake it for an inert constructor.
#[cfg(feature = "reducer")]
fn stdlib_reducible_heads(metta: &Metta) -> std::collections::HashSet<String> {
    use std::borrow::Cow;
    use hyperon_space::Space;
    let eq = Atom::sym("=");
    let space = metta.module_space(ModId::TOP);
    let mut heads = std::collections::HashSet::new();
    let _ = space.borrow().visit(&mut |atom: Cow<Atom>| {
        if let Atom::Expression(e) = &*atom {
            let cs = e.children();
            if cs.len() == 3 && cs[0] == eq {
                let head = match &cs[1] {
                    Atom::Expression(lhs) => lhs.children().first().cloned(),
                    other => Some(other.clone()),
                };
                if let Some(Atom::Symbol(s)) = head {
                    heads.insert(s.name().to_string());
                }
            }
        }
    });
    heads
}

/// The canonical reference path: evaluate one expression via the Hyperon
/// interpreter, reproducing `Metta::run`'s per-bang semantics.
pub struct ReferenceReducer<'a> {
    metta: &'a Metta,
}

impl<'a> ReferenceReducer<'a> {
    pub fn new(metta: &'a Metta) -> Self {
        Self { metta }
    }

    /// Evaluate one bang expression to its result multiset (or an error string,
    /// matching `Metta::run`'s contract).
    pub fn evaluate(&self, expr: Atom) -> Result<Vec<Atom>, String> {
        self.metta.evaluate_atom(expr)
    }
}

/// A set-up-once fixture for benchmarking reduction in isolation (Phase 10.5):
/// it holds a compiled program, the host policy, and the reference path so a
/// bench can time `reduce_in_mork`/`eval_reference` in a tight loop without
/// paying `Metta` construction, stdlib load, or parsing per iteration.
#[cfg(feature = "reducer")]
pub struct ReducerFixture<'a> {
    program: MorkProgram,
    host: StdHost,
    reference: ReferenceReducer<'a>,
}

#[cfg(feature = "reducer")]
impl<'a> ReducerFixture<'a> {
    /// Compile `equations` and capture the host policy + reference for `metta`
    /// (whose module space must already hold the program's definitions).
    pub fn new(metta: &'a Metta, equations: &[(Atom, Atom)]) -> Self {
        Self {
            program: MorkProgram::compile(equations),
            host: StdHost { space: metta.module_space(ModId::TOP) },
            reference: ReferenceReducer::new(metta),
        }
    }

    /// Reduce `bang` in MORK; returns `true` if it stayed in-MORK (no deopt).
    pub fn reduce_in_mork(&self, bang: &Atom) -> bool {
        let budget = Budget { max_steps: 1_000_000, max_results: usize::MAX, deadline: None };
        matches!(self.program.reduce(bang, &budget, &self.host), ReduceOutcome::Reduced { .. })
    }

    /// Evaluate `bang` via the reference interpreter (the oracle).
    pub fn eval_reference(&self, bang: &Atom) -> Result<Vec<Atom>, String> {
        self.reference.evaluate(bang.clone())
    }
}

/// Outcome of evaluating one bang expression through the tiered reducer.
pub struct BangOutcome {
    /// The bang's result multiset, or an error (mirrors `evaluate_atom`).
    pub results: Result<Vec<Atom>, String>,
    /// Whether the compiled path deopted to the reference interpreter.
    pub deopted: bool,
}

/// The tiered reducer: consult the compiled MORK path, and (until compilation
/// lands in 10.2) deopt to the reference interpreter. Owns the deopt handoff.
pub struct TieredReducer<'a> {
    reference: ReferenceReducer<'a>,
    /// `false` for `TM-F` (forced fallback: never attempt the compiled path);
    /// `true` for `TM-C` (attempt the compiled path first).
    compile_enabled: bool,
    /// The compiled program for `TM-C` (Phase 10.2b). `None` for `TM-F` and when
    /// the `reducer` feature is off (then `TM-C` deopts as in 10.1).
    #[cfg(feature = "reducer")]
    program: Option<MorkProgram>,
    /// The native fine-grained evaluator (T4): the first tier, for linear-time
    /// symbolic equational reduction. `None` for `TM-F` / unsupported programs.
    #[cfg(feature = "reducer")]
    native: Option<NativeEvaluator>,
}

impl<'a> TieredReducer<'a> {
    pub fn new(metta: &'a Metta, compile_enabled: bool) -> Self {
        Self {
            reference: ReferenceReducer::new(metta),
            compile_enabled,
            #[cfg(feature = "reducer")]
            program: None,
            #[cfg(feature = "reducer")]
            native: None,
        }
    }

    /// `TM-C` with a compiled program built from the scenario's equations, plus
    /// the native fine-grained evaluator (T4) as the first tier.
    #[cfg(feature = "reducer")]
    pub fn with_compiled(metta: &'a Metta, equations: &[(Atom, Atom)]) -> Self {
        // The native evaluator must deopt on stdlib functions it does not model
        // (e.g. `let`/`case`/`match`); compute that head set from the module space
        // *before* the user defs are added (so it is stdlib-only).
        let stdlib_heads = stdlib_reducible_heads(metta);
        Self {
            reference: ReferenceReducer::new(metta),
            compile_enabled: true,
            program: Some(MorkProgram::compile(equations)),
            native: NativeEvaluator::compile(equations, stdlib_heads),
        }
    }

    /// Evaluate one bang expression: try the compiled in-MORK path, then deopt to
    /// the reference interpreter, reporting whether a deopt happened.
    pub fn evaluate(&self, expr: Atom) -> BangOutcome {
        // T4 native tier (first): linear-time fine-grained symbolic equational
        // reduction. It answers the recursion subset the kernel cannot
        // (and the static gate would otherwise send to the reference); anything
        // outside its supported subset deopts to the tiers below.
        #[cfg(feature = "reducer")]
        if let Some(native) = &self.native {
            if let NativeOutcome::Reduced(results) = native.reduce(&expr) {
                return BangOutcome { results: Ok(results), deopted: false };
            }
        }
        #[cfg(feature = "reducer")]
        if let Some(program) = &self.program {
            // Static cost gate: keep fine-grained recursion off the in-MORK path
            // (correctness-neutral -- the reference still produces the result).
            if program.has_recursive_rules() && atom_depth(&expr) > GATE_MAX_DEPTH {
                metta_rs::counters::record_gate_preempt();
                let results = self.reference.evaluate(expr);
                return BangOutcome { results, deopted: true };
            }
            let budget = Budget {
                max_steps: 100_000,
                max_results: usize::MAX,
                deadline: Some(Instant::now() + GATE_DEADLINE),
            };
            let host = StdHost {
                space: self.reference.metta.module_space(ModId::TOP),
            };
            match program.reduce(&expr, &budget, &host) {
                ReduceOutcome::Reduced { results, delta } => {
                    // Commit deferred space mutations atomically (post-extraction);
                    // a deopt above would have left the live space untouched.
                    if !delta.is_empty() {
                        let _t =
                            metta_rs::counters::enter(metta_rs::counters::Phase::Commit);
                        let space = self.reference.metta.module_space(ModId::TOP);
                        let mut space = space.borrow_mut();
                        for op in delta {
                            match op {
                                SpaceOp::Add(atom) => {
                                    space.add(atom);
                                }
                                SpaceOp::Remove(atom) => {
                                    space.remove(&atom);
                                }
                            }
                        }
                    }
                    return BangOutcome { results: Ok(results), deopted: false };
                }
                ReduceOutcome::Deopt(_) => {} // fall through to the reference path
            }
        }
        let deopted = self.consult_compiled(&expr);
        let results = self.reference.evaluate(expr);
        BangOutcome { results, deopted }
    }

    /// Drive the compiled [`MorkReducer`] one step. Returns `true` if it deopted
    /// (the only outcome in 10.1) and the reference path must run. `TM-F` skips
    /// the attempt entirely (forced fallback).
    fn consult_compiled(&self, expr: &Atom) -> bool {
        if !self.compile_enabled {
            return true;
        }
        let mork = MorkReducer::new();
        let mut cursor = match mork.begin(expr.clone(), EvaluationContext::default()) {
            Ok(cursor) => cursor,
            Err(_) => return true,
        };
        let mut budget = Budget::unbounded();
        match cursor.step(&mut budget) {
            // 10.1: the compiled path always deopts.
            Ok(EvalStep::Deopt(DeoptReason::NotCompiledYet)) => true,
            Ok(EvalStep::Deopt(_)) => true,
            // Any non-deopt outcome (a future compiled result) means no deopt;
            // 10.1 never reaches this, but be explicit.
            _ => false,
        }
    }
}
