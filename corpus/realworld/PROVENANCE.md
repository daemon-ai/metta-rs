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

The upstream `LICENSE` is vendored at `metta-examples/LICENSE`. Files are
unmodified copies, preserving their original relative paths.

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

## Excluded for licensing (not vendored)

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
