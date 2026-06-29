# metta-rs

A native, [MORK](https://github.com/trueagi-io/MORK)-backed [MeTTa](https://metta-lang.dev/) evaluator in Rust, built for **exact behavioral parity with [Hyperon](https://github.com/trueagi-io/hyperon-experimental)** and measurable speed.

Reduction runs through a **tiered reducer**: a native evaluator accelerates a growing supported subset of MeTTa, and anything outside that subset *deopts* to the reference Hyperon interpreter. Deopt is the correctness mechanism, so results are never wrong (every result is differential-tested against Hyperon), and on the supported subset reduction is often dramatically faster.

## Architecture

```
reduce(bang) -> Engine C relational router (forward materialize) -> native evaluator -> reference interpreter
                                                                      (fine-grained)      (always correct)
                                                                                          + accelerated grounded ops
                                                                                            (Engine BC + tabling, any context)
```

Fine-grained reduction is the native evaluator (Engine A); set-at-a-time relational derivation is the in-MORK kernel (Engine C). Per-predicate accelerations are also exposed to the reference interpreter as **accelerated grounded operations** (`§14.19`): a recognized predicate is registered so the interpreter calls the fast engine for `(PRED ..)` *wherever it appears* -- bare, `assertEqual`-wrapped, or nested -- making acceleration compositional rather than whole-bang-only. There are two op kinds: a specialized `BackwardOp` (Engine BC, §14.18) and a general `TabledOp` (predicate tabling, §14.20) that memoizes a recursive read-only proof-search predicate while delegating its clause bodies to the reference interpreter. There is no fine-grained per-redex kernel reducer: an earlier compiled-MORK pump that tried this was retired (zero corpus wins, and a structural mismatch -- the kernel is set-at-a-time; see `references/MORK-MeTTa-Integration.md` §14.17), so a deopting bang goes straight to the reference with no wasted in-kernel churn.

- **Native evaluator** (`crates/metta-rs/src/eval.rs`): `Rc`-shared terms (O(1) bind/substitute), normal-form memoization, and head-indexed rule dispatch. The deterministic core is iterative (stack-safe for deep recursion). It covers deterministic recursion, grounded arithmetic + lazy `if`, and nondeterministic multiset reduction (`superpose`/`collapse`) on a strict soundness boundary: it only runs the program's own `=` rules, executes grounded ops via their real implementation, and special-cases a few *guarded* reserved forms. Everything else deopts.
- **`MorkSpace`**: a PathMap-backed `Space` with native byte-level matching and selectivity-ordered relational joins, validated against Hyperon's `match_atoms`/`complex_query`.
- **In-MORK relational engine** (`crates/metta-rs/src/derive.rs`): a semi-naive, set-at-a-time forward-chaining fixpoint. A deopt-gated auto-router answers clean forward-chaining programs driven by a *fixpoint driver* -- recognized **structurally** (a self-recursive `(= (DRIVER $p) (if CHECK Empty (DRIVER $p)))` saturation loop, any name, not the literal `rule-engine`) over rules of the form `(match &self BODY (if (not_exist HEAD) (add-atom &self HEAD) Empty))` -- by materializing their closure in-MORK; the reference then confirms the result over the saturated space, so the answer matches the oracle by construction. Order-dependent / non-monotone variants are rejected and deopt.
- **Backward-chaining tabled resolution -- Engine BC** (`crates/metta-rs/src/resolve.rs`): the goal-directed proof-search idiom `(bc depth goal)` -- `match &self` clause selection (single or conjunctive `(, p1 p2 ..)` premises), `let*` premise recursion, proof-term assembly -- is answered by depth-bounded SLD resolution with clause standardize-apart and SLG-style variant answer tabling (a clean-room reimplementation of the SWI/WAM algorithms; see `references/Backward-Chaining-Algorithms-SWI-PeTTa.md`). The reference re-derives shared sub-goals exponentially in depth, so this turns the chaining proof-search regime from a deopt (~1x) into a large win (`dtl-synthesize` ~185-540x at depth 3, completing depths where the reference times out), at exact differential parity. Grounded probability/truth combinators in `let*` bindings (e.g. `(* $pa $pg)`) are reduced via the reference, so **probabilistic backward chaining** routes too (`prob_chaining` ~44x). Engine BC is exposed as a **tabled grounded operation** (the unified accelerated-grounded-operation layer, §14.19), so it accelerates the backward predicate even when the call is `assertEqual`-wrapped or nested -- `proof_tree` ~4.9x, `dtl/curried` ~5.6x, `dtl/synthesize` ~9.3x, all at exact parity. Shapes outside the fragment (forward/echo, `if`/`case`) deopt at parity. See `references/MORK-MeTTa-Integration.md` §14.18-14.19.
- **General predicate tabling -- `TabledOp`** (`crates/metta-rs-harness/src/accel_tabling.rs`): proof-search predicates *outside* Engine BC's fragment (`if`/`case`/`superpose`/higher-order control) are tabled the SWI way -- a memoizing grounded op that **delegates clause bodies to the reference interpreter** (so the control fragment is handled faithfully, not reimplemented) while memoizing each call and rewriting nested self/mutual calls to re-hit the memo. The recognizer tables only recursive, read-only, **branching** (>= 2 recursive calls -- overlapping subproblems), **non-accumulating** predicates -- excluding linear recursion (no sharing; would overflow the re-entrant interpreter) and structural-growth recursion (unsound under non-ground tabling). This turns the reference's exponential re-derivation polynomial: `subtyping` ~4.3x, `inference_control` ~2.2x, `backward_via_forward` ~1.5x, at exact parity; non-tabled shapes (e.g. `lambda_abstraction`'s accumulating `bc`) decline and deopt at parity. See `references/MORK-MeTTa-Integration.md` §14.20.

## Performance

Measured with the `speedup` benchmark (median of 3 runs). **RG** = the Hyperon reference interpreter on a `GroundingSpace`; **TM-C** = this implementation (tiered reducer on a `MorkSpace`). Absolute milliseconds are machine-dependent; the ratios are the point. The benchmark checks RG-vs-TM-C result parity per program, so a speedup is never reported for a divergent result.

### Algorithmic micro-benchmarks

Where the native evaluator applies, it turns the reference interpreter's `O(depth^2)` fine-grained recursion into `O(depth)`, so the speedup grows with problem size:

| workload | RG (ms) | TM-C (ms) | speedup |
| --- | ---: | ---: | ---: |
| `arith` n=64 | 61.6 | 7.5 | 8.3x |
| `arith` n=256 | 628.5 | 11.0 | 57.4x |
| `arith` n=1024 | 9066.5 | 16.9 | **537.5x** |
| `recursion` n=32 | 15.6 | 7.2 | 2.2x |

(`arith` is a grounded countdown `(if (== $n 0) done (down (- $n 1)))` -- the workload class the native evaluator targets; `recursion` is structural Peano recursion, where the fixed per-run overhead dominates at these small sizes.)

### Relational (Engine C): scaled transitive closure

The corpus's relational programs are too small to show it, but the in-MORK relational engine (set-at-a-time forward chaining) wins increasingly with scale on transitive closure, where the reference forward-chains per match over an `O(n^2)` closure (`speedup --fc`):

| n edges | RG (ms) | TM-C (ms) | speedup |
| ---: | ---: | ---: | ---: |
| 4 | 134.9 | 48.7 | 2.8x |
| 8 | 1304.2 | 121.8 | 10.7x |
| 16 | 18368.5 | 417.6 | **44.0x** |
| 32 | timeout (>30s) | 1840.9 | - |

The *demand-driven* recursive idiom (`(unique (reach k0))` over a path-dense graph), where the reference is **exponential** (it re-derives once per path), is auto-routed too, via a general **tabling** engine (memoized backward chaining): `(unique (reach src))` is answered by the in-MORK closure (the distinct set), no exponential reference run (`speedup --dd`):

| n | RG (ms) | TM-C (ms) | speedup |
| ---: | ---: | ---: | ---: |
| 8 | 401.7 | 74.7 | 5.4x |
| 10 | 1177.4 | 83.5 | 14.1x |
| 12 | 4113.1 | 95.0 | **43.3x** |

Beyond n≈13 the reference can't even represent the collapsed exponential multiset (it returns empty / panics on `TK_MAX_EXPRESSION_SIZE`) while the routed path stays flat; the raw-kernel asymptotic magnitude is 1,000-33,000x (`closure_spike`). Only the `unique`-wrapped (set) form is routed; bare `(reach src)` keeps multiset semantics and deopts. This is the shape query-driven reasoning (e.g. `PLN.Query`) uses.

Reachability is now just one case: the tabling recognizer handles **any linear-recursive relational predicate** (conjunctive bodies, mutual recursion, n-ary predicates) — `(unique (PRED ground..))` is memoized to its distinct answer set while the reference recomputes per path (`speedup --tab`):

| n | conj | mutual | n-ary |
| ---: | ---: | ---: | ---: |
| 8 | 9.3x | 6.7x | 7.4x |
| 10 | 22.2x | 15.3x | 22.5x |
| 12 | **61.5x** | **83.9x** | **62.7x** |

### Incremental maintenance (Engine C)

Real reasoning is iterative -- assert facts, derive, assert more, re-derive (the PLN/DAS loop). The reference re-derives the whole growing closure every round; the router caches the prior closure (keyed by rule-set, with the base facts as the dependency set) and maintains it **incrementally**, deriving only the added fact's consequences (`speedup --incr`, base n=10, scaling rounds):

| rounds | RG (ms) | TM-C (ms) | speedup |
| ---: | ---: | ---: | ---: |
| 0 | 3423.2 | 74.4 | **46.0x** |
| 4 | 8314.5 | 438.8 | 18.9x |
| 8 | 19780.2 | 1136.4 | 17.4x |
| 16 | 75211.5 | 3477.4 | **21.6x** |

RG grows super-linearly (`O(rounds x closure)`) while TM-C grows ~linearly (round-0 from-scratch + per-round delta), so the gap widens. The cache's dedup-guarded commit also fixed a latent re-commit duplication on iterative re-runs (`MorkSpace` is a multiset). In-loop truth revision (below) is the propagating-truth follow-on; retraction (non-monotonic removals) is ruled out for this monotonic-accumulate idiom and falls back to a from-scratch recompute.

### NAL reasoning (Engine C)

NAL/PLN are the target reasoning workloads. Single-step inference (`|-`/`|~` over the vendored `lib_nal`/`lib_pln`) is irreducibly nondeterministic and deopts to the reference at parity. But real NAL reasoning is forward chaining -- a knowledge base closed under the inference rules -- which is a relational materialization and routes straight to Engine C. The scaled inheritance-deduction closure (`<a-->b>,<b-->c> |- <a-->c>`, `speedup --nal`) shows the win growing with KB size, exactly like transitive closure:

| n | RG (ms) | TM-C (ms) | speedup |
| ---: | ---: | ---: | ---: |
| 4 | 925.5 | 289.6 | 3.2x |
| 8 | 9955.6 | 803.8 | **12.4x** |
| 16 | timeout (>30s) | 3483.4 | - |
| 32 | timeout (>30s) | 13090.6 | - |

This is NAL accelerated by accelerating MeTTa (the generic relational engine), not by special-casing NAL.

The closure is also **truth-carrying**: a *valued* variant of the engine derives each belief's `(stv f c)` truth through the deduction (via `Truth_Deduction`) and answers by best-confidence. The same auto-router materializes the belief closure (structural join + per-derivation truth), so truth-faithful NAL reasoning gets the same acceleration (`speedup --nal-tv`):

| n | RG (ms) | TM-C (ms) | speedup |
| ---: | ---: | ---: | ---: |
| 4 | 1772.2 | 136.4 | **13.0x** |
| 8 | timeout (>30s) | 274.0 | - |
| 16 | timeout (>30s) | 233.2 | - |
| 32 | timeout (>30s) | 568.6 | - |

The same valued engine accelerates PLN (the `DeductionRevision` diamond via `lib_pln`'s `Truth__Deduction`). A statement reached by several paths keeps one belief per path and the query selects best-confidence (the upstream `PLN.Query` model).

### In-loop truth revision (Engine C)

Best-confidence discards evidence. The faithful NAL/PLN operation is **revision**: a statement reached by several derivations *pools* their evidence (`Truth_Revision`) into one higher-confidence belief, and that revised belief feeds the deeper deductions -- in-loop propagation (the truth-maintaining inference loop `PLN.Query`/DAS run). Revision uses NARS-style **evidential stamps**: each belief carries the base edges it used, and only *independent* (disjoint-stamp) derivations are pooled -- correlated evidence (shared sub-paths, cycles) is not double-counted. Pooling is a deterministic canonical fold (select highest-confidence disjoint derivations, fold ascending), so on a disjoint graph the routed belief matches the reference's N-way fold byte-for-byte while the engine stays flat (`speedup --rev`, multi-way disjoint fan-in):

| n | RG (ms) | TM-C (ms) | speedup |
| ---: | ---: | ---: | ---: |
| 20 | 363.6 | 8.7 | 42.0x |
| 40 | 1113.8 | 10.0 | 111.8x |
| 80 | 4269.9 | 9.1 | 470.8x |
| 160 | 24863.2 | 14.0 | **1775.8x** |

Shared-evidence and cyclic revision have no terminating reference oracle (the reference over-pools or loops), so they are validated by hand-computed unit tests, not the differential gate. **Retraction** is ruled out for the monotonic-accumulate `rule-engine` idiom (it never `remove-atom`s), so retracting stale derivations would diverge from the reference.

### Invalidation-aware runtime (cross-bang memo)

Caching across bangs is only safe if it is invalidated by mutation. `MorkStore` carries a monotonic **mutation epoch** (bumped on every add/remove); the tiered reducer memoizes each bang's result and reuses it when it is **space-independent** (a native result -- native reduction never reads the space, so it is reused even across mutations) or when the **epoch is unchanged** (space-reading results). A side-effecting bang moves the epoch and is never cached, so the memo is perfectly transparent -- every corpus program still matches the reference. Repeating the same heavy bang with no mutation between (`speedup --memo`) shows TM-C stay flat while the reference recomputes each time:

| k (repeats) | memo-native | memo-query |
| ---: | ---: | ---: |
| 2 | 434x | 9.7x |
| 4 | 906x | 24.9x |
| 8 | **2958x** | **46.9x** |

The epoch is **per relation** (namespace + head), not global: a cached query over relation B survives mutations to an unrelated relation A -- the iterative assert-A/query-B reasoning loop (PLN/DAS). A routed query repeated with unrelated asserts between repeats stays flat under TM-C while RG recomputes each round (`speedup --relmemo`):

| rounds | RG (ms) | TM-C (ms) | speedup |
| ---: | ---: | ---: | ---: |
| 4 | 639.8 | 7.8 | 82.5x |
| 8 | 1217.9 | 8.5 | 144.0x |
| 16 | 2586.6 | 7.8 | **333.5x** |

This is the foundation (per `references/MORK-MeTTa-Integration.md` §14.2/§14.13/§14.14) for safe incremental view maintenance and retraction/truth-maintenance under a mutable KB; the incremental-maintenance cache (above) takes the same per-relation fast-path (mutations to relations it does not read skip the re-derivation entirely).

### Real-world corpus

The full vendored corpus (`corpus/realworld/`, 47 third-party programs gated through the reference interpreter) is run under both backends and **differentially checked program-by-program** (`realworld_all_matches_reference`). The genuine native wins are deep numeric/symbolic recursion:

| program | RG (ms) | TM-C (ms) | speedup | native |
| --- | ---: | ---: | ---: | :---: |
| `collatz.peano` | 92.2 | 11.3 | **8.2x** | yes |
| `collatz.classical` | 34.6 | 10.6 | 3.3x | yes |
| `deontic_logic/.../token_emissions` | 12.4 | 6.3 | 2.0x | yes |
| `deontic_logic/sparql2metta/very_simple_inference_engine` | 12.1 | 6.8 | 1.8x | yes |
| `deontic_logic/sparql2metta/union` | 13.7 | 8.5 | 1.6x | no (deopt) |
| `game_of_clue` (deopts, but Engine B match) | 442.6 | 62.2 | **7.1x** | no (deopt) |
| `SICP_book/chapter_2_1` | 2166.7 | 2733.8 | 0.8x | no (deopt) |

**Honest summary.** Of the 47 programs: **9 are answered entirely by the native path** (geometric-mean speedup 1.80x on those, headlined by the two `collatz` variants); the rest use stdlib/corelib features the native evaluator does not model (`let`/`case`/`match`/`collapse`/set-ops/state, multi-file `import!`) and **deopt to the reference for correctness**. But "deopt" is not "slow": deopting programs run the reference reducer over a `MorkSpace`, so match-heavy ones still win via Engine B (`game_of_clue` 7.1x). Two caveats are stated plainly:

- **Deopt-path match cost (largely fixed).** A deopting program runs on `MorkSpace`, whose `match_atoms` was slower than `GroundingSpace` for the rule-dispatch hot path (`(= (Head args) $x)`, issued per reduction step) -- this, not the tiered machinery, was the source of sub-1x programs (a three-backend probe showed reference-on-MorkSpace ≈ tiered, both ~2-5x reference-on-GroundingSpace). Two fixes to the dynamic-candidate dispatch -- caching the decoded dynamic class unconditionally (with cheap per-query variable freshening) and **two-level head-indexing** it so a dispatch probes one bucket instead of scanning every rule -- lifted the worst cases (`SICP_2_1` 0.3x->0.8x, `logic.puzzle` 0.5x->1.0x, `functors.query` 0.2x->0.7x) and sped up the match-heavy wins further (`game_of_clue` 4.4x->7.1x). A further pass skips the indexed-candidate path entirely for all-dynamic (rule-only) namespaces, shaving another ~5-7% off the SICP class. A later spike (P4, `references/MORK-MeTTa-Integration.md` §14.16) found the dominant residual cost was a *wasted* scan: the head-index probed only one level into the first argument, so a ground-headed atom whose arg1 is itself an expression (a `(probability ((Name Likes Act) p))` fact, a higher-order SICP rule `(= ((lambda1 ..) $val) ..)`) got no key and was dumped into the always-scanned catch-all -- `unmatched/visited ≈ 0.99` on the scan-heavy programs. Making the key **descend the first argument's leftmost spine** to the first ground symbol (sound: two unifying atoms share a leftmost symbol, else one is variable-headed and lands in the always-visited catch-all) prunes those: `functors.query` 908728->60062 candidates (0.7x->**~1.1x**, now beats GroundingSpace), `combinator/tree` 70731->19503 (3.6x), the SICP class ~halves its wasted scan, and `game_of_clue` holds 7.1x. The remaining ~0.8x on the deepest numeric recursion (`SICP_2_1`) is the genuine **parity floor**: that dispatch issues millions of `match_atoms` that GroundingSpace's hashmap does too, so `MorkSpace` ties but cannot beat it on tiny KBs (native byte-unification of variable rules is blocked -- query groundeds live in a throwaway registry). Accelerating *past* parity there is the closed Engine A coverage problem (`case`/`let*`), not an Engine B one.
- **Coverage ceiling.** The native subset is deliberately narrow (deterministic + grounded-arithmetic recursion, plus a strictly-guarded slice of nondeterminism). Most real MeTTa is relational, nondeterministic, and mutable-KB -- exactly what currently deopts.

Three programs (`asc_rules`, `include_test`, `traverser.creation`) have documented divergences in the tiered harness's per-bang evaluation model for stateful / multi-file `import!` programs; `GroundingSpace` and `MorkSpace` agree on all of them (the space engine is correct), and they are tracked in `corpus/realworld_expected_fail.txt`. The benchmark flags them as `DIVERGED (expected)` rather than reporting a speedup.

### Reproduce

```
cargo run --release -p metta-rs-harness --features reducer --bin speedup -- --corpus all --emit-md speedup.md
```

## Correctness

Behavioral parity with Hyperon is the hard gate. The oracle is `Metta::run` itself: when a bang deopts, it is evaluated through the same interpreter entry point the reference backends use (not `evaluate_atom`, which can stop before re-reducing a grounded op's output), so the fallback is correct by construction. The non-reference tiers are sound by *declining* anything they cannot fully reduce -- the native evaluator deopts on every unmodeled corelib head and on the `Empty` no-result sentinel, a panic in any tier is caught and turned into a deopt, and a compiled result that still contains a reducible head is rejected.

Differential suites compare this implementation against the reference on a built-in corpus, randomized generated programs (with multiplicity), and the **entire** vendored real-world corpus (`realworld_all_matches_reference` -- every program differentially gated, RG vs RM and RG vs TM-C, which closed the coverage hole that had previously hidden divergences). An acceptance gate (`profile --check`) guards against allocation and scaling regressions. See `references/MORK-MeTTa-Integration.md` for the full design and roadmap.

## Layout

- `crates/metta-rs` — the evaluator, `MorkSpace`, codec, native matcher/join, tiered reducer.
- `crates/metta-rs-harness` — differential + benchmark harness (`differential`, `profile`, `speedup`, `corpus_gate` bins).
- `corpus/` — differential corpora, including the vendored real-world programs.
