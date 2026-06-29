# metta-rs

A native, [MORK](https://github.com/trueagi-io/MORK)-backed [MeTTa](https://metta-lang.dev/) evaluator in Rust, built for **exact behavioral parity with [Hyperon](https://github.com/trueagi-io/hyperon-experimental)** and measurable speed.

Reduction runs through a **tiered reducer**: a native evaluator and a set of in-MORK engines accelerate a growing supported subset of MeTTa, and anything outside that subset *deopts* to the reference Hyperon interpreter. Deopt is the correctness mechanism — every result is differentially tested against Hyperon, so results are never wrong — and on the supported subset reduction is often dramatically faster.

## Install

The toolchain and vendored upstreams (Hyperon, MORK, PathMap) are pinned via Nix:

```bash
nix develop                 # drops you into a shell with the right Rust toolchain
cargo build --workspace     # builds the library, CLI, and harness
```

The accelerated path needs the `reducer` feature (it pulls the MORK kernel); the CLI turns it on by default.

## Quick start

### Run a program (CLI)

```bash
# Accelerated (MorkSpace + tiered reducer):
cargo run -p metta-cli -- examples/hello.metta

# The same program through the unmodified Hyperon reference, for A/B checking:
cargo run -p metta-cli -- --reference examples/hello.metta
```

Both print one bracketed result group per `!`-bang:

```
[5]
[done]
[bob]
```

### Interactive REPL

```bash
cargo run -p metta-cli            # `metta>` prompt; multi-line forms; Ctrl-D to exit
```

### As a library

Add the runner crate and drive a program end-to-end:

```toml
[dependencies]
metta-rs-runner = { path = "crates/metta-rs-runner", features = ["reducer"] }
```

```rust
use metta_rs_runner::MettaRunner;

let runner = MettaRunner::tiered(None);        // accelerated; ::reference(None) for the oracle
let run = runner.run_source("(= (f $x) (* $x $x))\n!(f 7)\n");
assert!(run.error.is_none());
println!("{:?}", run.groups);                  // [[49]]

// or run a file (its parent is the import! search dir):
let run = runner.run_file(std::path::Path::new("examples/hello.metta")).unwrap();
```

`MettaRunner` holds its `Metta`, so definitions and committed effects accumulate across `run_source` calls (REPL semantics). The lower-level `TieredReducer` and the `run_program`/`build_metta` primitives are also public for embedders that drive their own `Metta`.

### Persist the atomspace

The `&self` atomspace can be saved to disk and reloaded (a portable, human-readable s-expr snapshot, grounded-atom-safe):

```bash
metta --save kb.metta program.metta      # dump &self after running program.metta
metta --load kb.metta query.metta        # reload &self before running query.metta
```

In the REPL: `:save <path>` / `:load <path>`. As a library, `MettaRunner::save_space(path)` / `load_space(path)` write/read this s-expr format directly.

**Fast binary `.paths` snapshot.** For large *grounded-free* spaces (relational KBs of symbols/expressions, no numbers/strings/`State`) the raw PathMap-trie snapshot is much faster and smaller than s-expr. The CLI exposes it via `--save-paths`/`--load-paths`, which **prefer the binary format and automatically fall back to s-expr** when the space has grounded atoms or `--reference` is used (the file is self-describing, so `--load-paths` auto-detects which it was):

```bash
metta --save-paths kb.snap program.metta     # binary if grounded-free, else s-expr
metta --load-paths kb.snap query.metta        # auto-detects the format
```

(REPL: `:save-paths`/`:load-paths`; library: `MettaRunner::save_snapshot`/`load_snapshot`, returning the `SnapshotFormat` used.) The lowest level is `MorkSpace::save_paths`/`load_paths` (and `MorkStore::save_paths`/`load_paths`), which take a byte stream and write the raw `.paths` trie directly — the format the at-scale round-trip below uses; it errors (does not corrupt) if the space contains grounded atoms:

```rust
use metta_rs::MorkSpace;
let space = MorkSpace::standalone();
// ... add grounded-free facts (symbols / expressions only) ...
space.save_paths(&mut std::fs::File::create("kb.paths")?)?;   // &mut impl Write
let restored = MorkSpace::standalone();
restored.load_paths(std::fs::File::open("kb.paths")?)?;        // impl Read
```

### Benchmark a program against the reference

```bash
cargo run --release -p metta-rs-harness --features reducer --bin speedup -- \
  --file path/to/program.metta
```

This times RG (Hyperon reference) vs TM-C (this implementation), **parity-gated** (a speedup is only reported when the results agree), and prints one row.

## Performance

Measured with the `speedup` benchmark (median of 3 runs). **RG** = the Hyperon reference interpreter on a `GroundingSpace`; **TM-C** = this implementation (tiered reducer on a `MorkSpace`). Absolute milliseconds are machine-dependent; the ratios are the point. Parity is checked per program, so a speedup is never reported for a divergent result.

**Algorithmic recursion** — where the native evaluator applies, it turns the reference's `O(depth^2)` fine-grained recursion into `O(depth)`, so the win grows with size:

| workload | RG (ms) | TM-C (ms) | speedup |
| --- | ---: | ---: | ---: |
| `arith` n=64 | 61.6 | 7.5 | 8.3x |
| `arith` n=256 | 628.5 | 11.0 | 57.4x |
| `arith` n=1024 | 9066.5 | 16.9 | **537.5x** |

**Relational / NAL reasoning (in-MORK Engine C)** — set-at-a-time forward chaining wins increasingly with scale on transitive closure / inheritance deduction (the reference forward-chains per match over an `O(n^2)` closure, and times out where TM-C stays fast):

| n | transitive closure | NAL deduction closure | demand-driven `(unique (reach))` |
| ---: | ---: | ---: | ---: |
| small | 2.8x | 3.2x | 5.4x |
| mid | 10.7x | 12.4x | 14.1x |
| large | **44.0x** (RG timeout beyond) | RG timeout | **43.3x** |

**In-loop truth revision** (NAL/PLN evidence pooling with NARS-style stamps) scales to **~1776x** at multi-way disjoint fan-in. **Cross-bang memoization** (invalidation-aware, per-relation epochs) keeps a repeated query flat while the reference recomputes: up to **~2958x**.

**Real-world corpus** (`corpus/realworld/`, third-party programs, each differentially gated RG vs TM-C). Genuine native wins are deep numeric/symbolic recursion (`collatz.peano` ~8.2x); match-heavy programs that deopt still win via `MorkSpace`'s native matcher (`game_of_clue` ~7.1x); the slowest deep-numeric deopts sit at the documented ~0.8x match-dispatch parity floor. Proof-search programs are accelerated by the backward-chaining (Engine BC) and general predicate-tabling engines (`dtl/synthesize` ~9–540x, `subtyping` ~4.3x, `inference_control` ~2.2x).

Reproduce the full set:

```bash
cargo run --release -p metta-rs-harness --features reducer --bin speedup -- --corpus all --emit-md speedup.md
```

See [`references/MORK-MeTTa-Integration.md`](references/MORK-MeTTa-Integration.md) for the engines, the measured deferrals, and the full design.

## Large atomspaces (MORK at scale)

MORK's `PathMap` trie is built for large atomspaces (MORK's own repo demonstrates ~1B atoms). The `bench_runner` validates this for metta-rs **MORK-only at scale** — the Hyperon reference `GroundingSpace` is excluded above `--reference-max-size` (it OOMs well before this band; this is MORK/PathMap scaling validation, not a reference comparison):

```bash
cargo run --release -p metta-rs-harness --features count-alloc --bin bench_runner -- \
  --sizes 1000000,10000000 --max-size 10000000 --reference-max-size 1000000
```

At **1,000,000 atoms** (a single representative run, machine-dependent): `MorkSpace` holds them at ~92 bytes/atom; **exact / anchored queries stay flat at ~0–1 µs** (indexed lookup does not degrade with size); and a binary `.paths` snapshot is ~6.3 MB and round-trips (save ~1.1 s, load ~0.18 s, post-load query ~26 µs). The `count-alloc` feature installs the byte-counting allocator for the memory matrix (it is off by default so a `reducer`-enabled workspace build has a single global allocator).

## Correctness

Behavioral parity with Hyperon is the hard gate. When a bang deopts, it is evaluated through the same `Metta::run` interpreter entry point the reference uses, so the fallback is correct by construction. The non-reference tiers are sound by *declining* anything they cannot fully reduce: the native evaluator deopts on every unmodeled corelib head and on the `Empty` sentinel, a panic in any tier is caught and turned into a deopt, and a result that still contains a reducible head is rejected. Differential suites compare this implementation against the reference on a built-in corpus, randomized generated programs, and the **entire** vendored real-world corpus (`realworld_all_matches_reference`).

## Layout

```
crates/
  metta-rs         — core: MorkSpace/MorkStore (PathMap trie + codec + native
                     matcher/join), the engines (eval = Engine A native evaluator,
                     derive = Engine C relational, resolve = Engine BC backward),
                     and atomspace persistence.
  metta-rs-runner  — the consumable accelerated evaluator: the TieredReducer +
                     accelerated grounded ops + the MettaRunner facade
                     (run_source/run_file, save_space/load_space). Deps Hyperon.
  metta-cli        — the `metta` binary: run a file, REPL, --save/--load.
  metta-rs-harness — differential + benchmark harness (speedup, profile,
                     differential, corpus_gate, bench_runner bins).
corpus/            — differential corpora, including the vendored real-world programs.
references/        — the design document and algorithm extractions.
examples/          — sample .metta programs.
```

## Full real-world corpus results

Per-program RG (Hyperon reference, `GroundingSpace`) vs TM-C (this implementation, tiered reducer on `MorkSpace`) over the **entire** vendored real-world corpus (`corpus/realworld/`), parity-gated (a speedup is only reported when the results agree). Median of 3 runs; absolute milliseconds are machine-dependent — the ratios are the point.

**71 programs: 13 answered entirely natively** (geomean **2.87x** on those); the rest deopt to the reference for correctness — and "deopt" is not "slow": match-heavy programs still win via `MorkSpace`'s native matcher (`game_of_clue` 6.7x) and proof-search via the backward-chaining / tabling engines (`prob_chaining` 46x, `dtl.synthesize` 9.6x, `subtyping` 4.0x). The slowest deep-numeric deopts sit at the documented ~0.8x match-dispatch parity floor. **2** programs have documented divergences (stateful / multi-file `import!`, tracked in `corpus/realworld_expected_fail.txt`), flagged `DIVERGED (expected)`; **0** unexpected divergences.

Reproduce:

```bash
cargo run --release -p metta-rs-harness --features reducer --bin speedup -- --corpus all --emit-md speedup.md
```

| program | RG (ms) | TM-C (ms) | speedup | native |
| --- | ---: | ---: | ---: | :---: |
| `SICP_book.chapter_1_1` | 133.2 | 143.2 | 0.9x | no (deopt) |
| `SICP_book.chapter_1_3` | 2510.8 | 2959.8 | 0.8x | no (deopt) |
| `SICP_book.chapter_1_3_2` | 1276.0 | 1275.7 | 1.0x | no (deopt) |
| `SICP_book.chapter_2_1` | 1902.7 | 2245.2 | 0.8x | no (deopt) |
| `aunt-kg.baseline_formulation` | 31.7 | 21.3 | 1.5x | no (deopt) |
| `chaining.backward_via_forward` | 523.7 | 320.8 | 1.6x | no (deopt) |
| `chaining.dtl.curried` | 83.6 | 15.9 | 5.3x | no (deopt) |
| `chaining.dtl.forward` | 33.7 | 33.3 | 1.0x | no (deopt) |
| `chaining.dtl.synthesize` | 136.9 | 14.3 | 9.6x | no (deopt) |
| `chaining.inference_control` | 2341.8 | 955.4 | 2.5x | no (deopt) |
| `chaining.iterative` | 138.7 | 137.6 | 1.0x | no (deopt) |
| `chaining.lambda_abstraction` | 56.6 | 56.6 | 1.0x | no (deopt) |
| `chaining.metamath.pc_backward` | 46.6 | 7.0 | 6.7x | yes |
| `chaining.metamath.pc_density` | 119.1 | 7.6 | 15.6x | yes |
| `chaining.metamath.pc_forward` | 660.4 | 655.3 | 1.0x | no (deopt) |
| `chaining.modal_logic` | 100.6 | 94.9 | 1.1x | no (deopt) |
| `chaining.prob_chaining` | 520.9 | 11.3 | 46.2x | yes |
| `chaining.proof_tree` | 92.4 | 18.4 | 5.0x | no (deopt) |
| `chaining.subtyping` | 2400.4 | 604.7 | 4.0x | no (deopt) |
| `chaining.synthesis` | 186.1 | 124.9 | 1.5x | no (deopt) |
| `chaining.synthesis_superpose` | 7.6 | 7.9 | 1.0x | no (deopt) |
| `collatz.classical` | 38.2 | 7.0 | 5.4x | yes |
| `collatz.peano` | 82.0 | 7.1 | 11.6x | yes |
| `combinator-calculi.tree` | 199.7 | 213.1 | 0.9x | no (deopt) |
| `deontic_logic.examples` | 13.6 | 14.3 | 1.0x | no (deopt) |
| `deontic_logic.functional_examples.cd_dts_example_4` | 8.1 | 7.0 | 1.1x | yes |
| `deontic_logic.functional_examples.sea_fence_1` | 9.3 | 9.9 | 0.9x | no (deopt) |
| `deontic_logic.functional_examples.sea_fence_2` | 8.8 | 7.7 | 1.1x | yes |
| `deontic_logic.infer` | 28.1 | 26.0 | 1.1x | no (deopt) |
| `deontic_logic.maker_atlas_examples.ctDTS` | 8.3 | 7.9 | 1.1x | no (deopt) |
| `deontic_logic.maker_atlas_examples.endgame_mip_amendment` | 8.0 | 6.0 | 1.3x | yes |
| `deontic_logic.maker_atlas_examples.governance_scope` | 8.3 | 8.0 | 1.0x | no (deopt) |
| `deontic_logic.maker_atlas_examples.sky_primitives.asc_rules.asc_rules` | 7.4 | 8.2 | - | DIVERGED (expected) |
| `deontic_logic.maker_atlas_examples.sky_primitives.spark_artifact.include_test` | 12.4 | 12.5 | 1.0x | no (deopt) |
| `deontic_logic.maker_atlas_examples.sky_primitives.spark_artifact.spark_artifact_edits` | 12.3 | 10.4 | 1.2x | no (deopt) |
| `deontic_logic.maker_atlas_examples.sky_primitives.spark_artifact.token_emissions` | 7.9 | 5.9 | 1.3x | yes |
| `deontic_logic.maker_atlas_examples.stability_advisory` | 7.9 | 6.9 | 1.1x | yes |
| `deontic_logic.maker_atlas_examples.support_advisory_council_membership_management` | 8.0 | 7.5 | 1.1x | yes |
| `deontic_logic.sparql2metta.bind` | 9.3 | 9.1 | 1.0x | no (deopt) |
| `deontic_logic.sparql2metta.construct` | 6.6 | 7.3 | 0.9x | no (deopt) |
| `deontic_logic.sparql2metta.filter` | 8.1 | 8.9 | 0.9x | no (deopt) |
| `deontic_logic.sparql2metta.transitive_closure_clr` | 91.6 | 20.5 | 4.5x | no (deopt) |
| `deontic_logic.sparql2metta.transitive_closure_clr2` | 575.2 | 540.1 | 1.1x | no (deopt) |
| `deontic_logic.sparql2metta.union` | 8.1 | 8.7 | 0.9x | no (deopt) |
| `deontic_logic.sparql2metta.very_simple_inference_engine` | 6.8 | 6.6 | 1.0x | yes |
| `fizzbuzz.classical` | 190.2 | 177.4 | 1.1x | no (deopt) |
| `fizzbuzz.constructive` | 2046.3 | 2110.6 | 1.0x | no (deopt) |
| `fizzbuzz.simple` | 142.9 | 160.9 | 0.9x | no (deopt) |
| `functors.query` | 143.1 | 146.3 | 1.0x | no (deopt) |
| `game_of_clue.game_of_clue` | 380.7 | 57.2 | 6.7x | no (deopt) |
| `logic.puzzle` | 151.2 | 156.0 | 1.0x | no (deopt) |
| `metta_amr.metta_to_amr.amr-connect` | 7.5 | 7.4 | 1.0x | no (deopt) |
| `metta_amr.metta_to_amr.dep-types` | 7.0 | 6.7 | 1.1x | no (deopt) |
| `metta_amr.metta_to_amr.instances` | 7.7 | 7.9 | 1.0x | no (deopt) |
| `metta_amr.metta_to_amr.user` | 8.1 | 9.9 | 0.8x | no (deopt) |
| `nal.nal_closure` | 432.7 | 47.2 | 9.2x | no (deopt) |
| `nal.nal_closure_tv` | 85.2 | 24.0 | 3.5x | no (deopt) |
| `nal.nal_inference` | 133.1 | 134.5 | 1.0x | no (deopt) |
| `nal.nal_revision` | 41.3 | 51.7 | 0.8x | no (deopt) |
| `nal.nal_temporal` | 52.7 | 52.9 | 1.0x | no (deopt) |
| `perfect-numbers.basic` | 2369.4 | 2224.5 | 1.1x | no (deopt) |
| `pln.pln_closure_tv` | 156.4 | 40.6 | 3.8x | no (deopt) |
| `pln.pln_inference` | 204.2 | 206.8 | 1.0x | no (deopt) |
| `recursion-schemes.src.examples.benchmark` | 7.1 | 7.2 | 1.0x | no (deopt) |
| `recursion-schemes.src.examples.expression` | 9.1 | 7.8 | 1.2x | no (deopt) |
| `recursion-schemes.src.schemes` | 6.4 | 6.4 | 1.0x | no (deopt) |
| `red-black-lambda.lambda-theory` | 6.4 | 6.2 | 1.0x | yes |
| `relational.demand_reach` | 31.6 | 6.6 | 4.8x | no (deopt) |
| `stack-based.interpreter` | 7.8 | 7.9 | 1.0x | no (deopt) |
| `stack-based.rewrites` | 14.0 | 18.4 | 0.8x | no (deopt) |
| `traverser.creation` | 17.0 | 10.8 | - | DIVERGED (expected) |
