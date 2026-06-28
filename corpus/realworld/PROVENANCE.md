# Real-world MeTTa corpus

This directory holds third-party MeTTa programs used as evaluation/benchmark
workloads for metta-rs. Every program here was **gated through the reference
Hyperon interpreter** (`Backend::ReferenceGrounding`, i.e. `Metta::new` with the
full corelib/stdlib) by the `corpus_gate` binary and **evaluated cleanly** (at
least one `!`-bang, no `(Error ...)` result, no panic/timeout/abort). Programs
that failed the gate (multi-file `import!` dependencies, parse errors, reference
panics, divergence) are intentionally excluded so the corpus is reproducible.

Re-run the gate:

```
cargo run --release -p metta-rs-harness --bin corpus_gate -- \
  --roots references/metta-examples --emit-json /tmp/corpus-gate.json
```

## Sources

| Subdir | Repo | Commit | License |
| --- | --- | --- | --- |
| `metta-examples/` | https://github.com/trueagi-io/metta-examples | `125b9524e604dbfc1d52e7b22ac73a2dbdbcb71f` | MIT |
| `chaining/` | (original works -- clean-room rewrites, see below) | n/a | MIT (this tree) |

The upstream `LICENSE` is vendored at `metta-examples/LICENSE`. Files under
`metta-examples/` are unmodified copies, preserving their original relative
paths. Files under `chaining/` are **not** third-party copies -- they are
original reimplementations authored in this tree (see "Chaining workloads"
below), so they carry no upstream provenance and this tree's MIT license.

## Adapted NAL / PLN reasoning programs (`metta-examples/nal/`, `metta-examples/pln/`)

These are **adaptations**, not unmodified copies. They port the trueagi-io NAL
and PLN reasoning examples onto the lightweight, self-contained MeTTa libraries
so they run under the reference interpreter with **no network `git-import!`**.

| File | Role | Adapted from |
| --- | --- | --- |
| `nal/lib_nal.metta` | NAL truth functions + NAL-1..5 `\|-nal` rules + NAL-7 `\|-nal7` rules; single-step `\|-` / `\|-t` operators | hyperon-experimental NAL port (`references/lib_nal.metta`); NAL-7 temporal rules added |
| `nal/nal_stdlib.metta` | helper prelude (`min`/`max`, `(empty)` catch-alls, 1-arg operator variants) | corpus adaptation (see file header) |
| `nal/nal_inference.metta` | NAL-1..5 inference workload (deduction, induction, abduction, exemplification, revision, similarity/comparison/analogy, set + intersection decomposition, products, implication, negation, conjunction) | OpenNARS-for-Applications `examples/nal/{penguin,duck,similarities,symmetry,numbers}.nal` (MIT), re-expressed declaratively |
| `nal/nal_temporal.metta` | NAL-7 temporal workload (`=/>`, `=\|>`, `</>`, `<\|>`, `&/`) via `\|-t` | OpenNARS-for-Applications `examples/nal/{numbers,symmetry,door}.nal` (MIT) |
| `nal/nal_closure.metta` | NAL forward-chaining closure (inheritance deduction + similarity symmetry + implication transitivity) in the `rule-engine`/`not_exist` idiom -> routed to Engine C (in-MORK set materialization) | NAL-1/2/5 semantics of `references/lib_nal.metta`, expressed as the corpus `very_simple_inference_engine` forward-chaining idiom |
| `nal/nal_closure_tv.metta` | truth-*carrying* NAL deduction closure: beliefs carry `(stv f c)` computed by `Truth_Deduction` through the closure, answered by best-confidence -> routed to the valued Engine C materializer | NAL-1 deduction with truth, `references/lib_nal.metta` `Truth_Deduction` |
| `nal/nal_revision.metta` | in-loop truth-*revision* closure: a statement reached by two paths pools their evidence via `Truth_Revision` into one belief that feeds deeper deductions (propagation to fixpoint) -> routed to the revising Engine C engine | `references/lib_nal.metta` `Truth_Deduction`+`Truth_Revision` over the `DeductionRevision` diamond |
| `pln/pln_closure_tv.metta` | PLN truth-carrying deduction closure (the `DeductionRevision` diamond), via `lib_pln`'s 5-ary `Truth__Deduction`, best-confidence query -> same valued Engine C path | trueagi-io/PLN `examples/DeductionRevision.metta` over the simple `references/lib_pln.metta` |
| `relational/demand_reach.metta` | demand-driven (backward) recursive reachability `(unique (reach k0))` over a Fibonacci-path DAG -> routed to the in-MORK reflexive-transitive closure (the exponential-reference Engine C win; the shape query-driven reasoning uses) | the `tests/closure_spike.rs` reachability idiom, made a routed end-to-end program |
| `pln/lib_pln.metta` | PLN truth functions + `\|~pln` inference rules; single-step `\|~` operator | hyperon-experimental PLN port (`references/lib_pln.metta`, the simple variant) |
| `pln/pln_stdlib.metta` | helper prelude (`min`/`max`, `(empty)` catch-alls, 1-arg `\|~`, guard `False` fallbacks) | corpus adaptation (see file header) |
| `pln/pln_inference.metta` | one bang per `\|~pln` rule (deduction, induction, abduction, modus ponens, symmetric MP, inversion, equivalence-to-implication, transitive similarity, evaluation/member, negation) plus the `DeductionRevision` two-path scenario | trueagi-io/PLN `examples/DeductionRevision.metta`, `examples/Smokes.metta`, `ruletests/*.metta` |

Adaptation rationale (kept isolated in the `*_stdlib.metta` preludes so the
library files stay close to upstream):

1. **No network imports.** Upstream uses `(library lib_import)` + `git-import!`
   of the PLN/NAL packages. We vendor the libraries locally and `import! &self`
   them as sibling modules (`working_dir` resolution), the same mechanism as the
   other multi-file corpus programs.
2. **`min`/`max`.** The corelib ships only `min-atom`/`max-atom`; the libraries'
   `Truth_Revision`/`Truth__Revision` need binary `min`/`max`, defined in the
   prelude.
3. **Forced collapse in the operators.** `unique-atom` does not pre-evaluate its
   argument in this interpreter, so the upstream `(unique-atom (collapse ...))`
   nesting stays stuck; the operators are rewritten to the `let`-forced form
   `(let $c (collapse ...) (unique-atom $c))` (exactly stdlib's own `unique`
   pattern). 1-arg operator variants are added for the single-premise rules.
4. **`(empty)` catch-alls + guard `False` fallbacks** make premise pairs that
   match no rule (or a guard that is undefined for a link type) reduce to
   `(empty)` (removed) instead of leaving a stuck `(|-nal ...)` / `(if ...)`
   term, so the operators return only real, computed `(stv ...)` conclusions.

These programs gate cleanly under the reference interpreter (RG). The single-step
`nal_inference`/`nal_temporal`/`pln_inference` programs reduce through deep
`collapse`/`superpose`/`unique-atom` chains defined in the `import!`-ed library
modules; the tiered reducer (TM-C) deopts on that machinery and runs them on the
reference path, reaching RG-vs-TM-C parity (no speedup -- nondeterministic).

`nal_closure.metta` is different: it expresses NAL reasoning as a forward-chaining
*closure* in the `rule-engine`/`not_exist` idiom, which the tiered reducer's
auto-router materializes set-at-a-time in MORK (Engine C). It reaches RG parity
and is *accelerated* (the per-match reference forward chaining over the O(n^2)
closure explodes while the in-MORK materialization scales gently; see the scaled
`speedup --nal` curve and `tests/engine_c_scale.rs`).

`nal_closure_tv.metta` and `pln_closure_tv.metta` extend that to *truth-carrying*
closures: each derived belief records the `(stv f c)` truth computed along its
derivation, and the query selects best-confidence. The valued auto-router runs the
belief closure (structural join in Rust + per-derivation truth via the native
`Truth_*` evaluator, reference fallback), reaching RG parity and the same
asymptotic acceleration (`speedup --nal-tv`).

`nal_revision.metta` closes the remaining gap: in-loop truth *revision*. Instead of
keeping one belief per path and picking best-confidence, it pools a statement's
distinct derivations' evidence via `Truth_Revision` into a single higher-confidence
belief, and that revised belief feeds the deeper deductions (propagation to a least
fixpoint -- the truth-maintaining inference loop `PLN.Query`/DAS run). The reference
recurses per path, re-revising the whole sub-fixpoint at each node (exponential);
the auto-router computes the revised-belief fixpoint directly (recompute-all rounds
in Rust). Every statement has at most two derivations, so the revision fold is a
single exactly-commutative pairwise combine and the routed belief matches the
reference byte-for-byte (`speedup --rev`, `tests/engine_c_scale.rs`).

## Multi-file programs

Some programs `(import! &self <sibling>)` other modules. The gate and the
`realworld` harness module resolve these by setting the runner's
`Environment` working directory to the program's own directory (see
`Backend::build_metta_with_workdir`), so `import! foo` resolves to
`<dir>/foo.metta` exactly as upstream intends. For such programs the gate
vendors the **entire import closure** (entry + transitively imported sibling
`.metta` files, including bang-less library files), and the manifest records a
`working_dir` and `deps` list plus `"multi_file": true`. Programs whose imports
are Python (`.py`), use the illegal `name.metta` import form, or reference
namespaced packages (e.g. PLN `metta:common:Num`) do not resolve and are not
vendored.

## Chaining workloads (`chaining/`) -- clean-room rewrites

The `chaining/` subtree holds **original reimplementations** of the chaining
benchmarks from the GPL-3.0 `metta-chaining-examples` repo
(https://github.com/trueagi-io/metta-examples chaining module). Because that
repo is **copyleft (GPL-3.0)** it is *not* vendored (same policy as the AGPL
exclusion below). Instead each workload was reimplemented from scratch: the
content reproduced is standard, non-copyrightable mathematics (modus ponens over
the Lukasiewicz axioms, depth/size-bounded Curry-Howard proof search, transitive
ordering), and no GPL-3 source text was copied. These files are marked
`"source": "chaining-rewrite"`, `"license": "MIT"` in the manifest.

These add the regime the rest of the corpus lacks: **depth/size/density-bounded
proof-term search over a rule/axiom knowledge base** (term *construction*, not
relational reachability), the question the upstream metamath benchmark frames as
MORK-style materialization vs per-match interpretation.

| File | Workload |
| --- | --- |
| `chaining/metamath/pc_forward.metta` | full forward proof generation over the 3 Lukasiewicz axioms (dense, materialization-friendly) |
| `chaining/metamath/pc_backward.metta` | full backward (goal-directed) proof enumeration |
| `chaining/metamath/pc_density.metta` | theorem queries sweeping solution density (axiom instance -> impid -> id -> absurd query) |
| `chaining/dtl/synthesize.metta` | generic depth-bounded typed (Curry-Howard) synthesis, uncurried |
| `chaining/dtl/forward.metta` | generic forward typed chaining |
| `chaining/dtl/curried.metta` | curried backward + forward chaining (partial application) |
| `chaining/inference_control.metta` | controlled backward chaining: depth control vs reasoning-guided rule pruning |
| `chaining/iterative.metta` | iterative forward chaining (assert/derive/assert loop) |
| `chaining/modal_logic.metta` | doxastic logic via context-switching backward chaining |
| `chaining/lambda_abstraction.metta` | backward chaining with lambda abstraction (implication proofs) |
| `chaining/proof_tree.metta` | curried chainers producing fully annotated proof trees |
| `chaining/subtyping.metta` | subtyping via typed synthesis (reflexive/transitive/function/coercion) |
| `chaining/synthesis.metta` | proof synthesis over a NAL-style inheritance KB |
| `chaining/backward_via_forward.metta` | size-bounded backward search + backward-chaining-via-forward emulation |
| `chaining/prob_chaining.metta` | probabilistic backward chaining (problog-style probability propagation) |
| `chaining/synthesis_superpose.metta` | generate-and-type-check synthesis via `superpose` |

To keep the proof search isolated and **so both backends (reference and the
tiered reducer) see the same knowledge base across bangs**, axioms/rules are
stored as constructor-wrapped facts in the module space `&self` -- `(ax ..)`,
`(rule ..)`, `(kbe ..)`, `(belief ..)` -- rather than in `bind!`-created named
spaces (a named space is not carried across the tiered reducer's per-bang
model). All 16 gate cleanly under the reference interpreter and reach RG-vs-TM-C
parity (they deopt: the native evaluator does not model named-space
`match`/`let*`/`superpose`/`collapse` proof search). The single-step
`metta-rs-harness` taxonomy generators (`taxonomy::pc_backward_chain`,
`pc_forward_chain`, `pc_density`, `dtl_synthesize`, `bwd_via_fwd`) reuse these
workloads parameterized by depth/size/index for the `speedup` scaling curves and
the `tests/chaining_scale.rs` parity gate.

A couple of upstream programs were *not* ported: `no-depth` (depends on
MeTTaLog-only `limit`/unbounded recursion) and the RNG sampler in
`prob-chaining`/`categorical-sampler` (depends on the `random` module; the
probability-propagation core is kept in `prob_chaining.metta`).

## Excluded for licensing (not vendored)

The GPL-3.0 `metta-chaining-examples` repo is reimplemented (see "Chaining
workloads" above), not vendored, for the same copyleft reason as below.

The `pln-experimental` repo (https://github.com/trueagi-io/pln-experimental,
commit `5291791005c44a3efeab93fe9ceb3b969eac96dc`) is licensed **AGPL-3.0**.
Five of its programs passed the gate:

- `synthesis/experiments/non-determinism.metta`
- `synthesis/experiments/self-contained-synthesize.metta`
- `synthesis/experiments/synthesize-via-superpose.metta`
- `synthesis/experiments/unify-via-case.metta`
- `synthesis/experiments/unify-via-let.metta`

These are **deliberately not vendored** here to avoid importing AGPL copyleft
obligations into this tree. They remain available under the gate if AGPL
inclusion is later approved; see `corpus-manifest.json` (`vendored: false`).

## Manifest

`corpus-manifest.json` is the machine-readable index the harness loads from:
one record per program with its corpus-relative path, source, license, gate
status, and (after characterization) feature class and cost.
