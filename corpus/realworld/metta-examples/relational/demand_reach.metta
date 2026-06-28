;; Demand-driven (backward) reachability -- the Engine C exponential-reference win.
;;
;; `reach` is the recursive reflexive-transitive reachability function over the
;; binary relation `edge`. The reference interpreter evaluates it demand-driven:
;; `(reach $x)` recurses into every successor, re-deriving `reach(k)` once per
;; *path* to it. On a branching (Fibonacci-path) DAG the number of paths grows
;; exponentially, so the reference does exponential work -- even though the
;; *distinct* reachable set is just {k0..kn}. Wrapping the query in `unique`
;; deduplicates that multiset to the set.
;;
;; The tiered reducer's auto-router recognizes `(unique (reach src))` over this
;; idiom and computes the reflexive-transitive closure set-at-a-time in MORK
;; (polynomial), returning exactly the distinct set -- the 1e3-3.4e4x Engine C
;; acceleration measured raw-kernel in `tests/closure_spike.rs`, now end-to-end.
;;
;; This is the shape query-driven reasoning uses (goal-directed backward
;; derivation), e.g. PLN.Query. The graph must be a DAG: the in-MORK closure
;; terminates on cycles, but the demand-driven reference does not.

;; Fibonacci-path DAG: edges i -> i+1 and i -> i+2 (many paths, set {k0..k7}).
(edge k0 k1)
(edge k0 k2)
(edge k1 k2)
(edge k1 k3)
(edge k2 k3)
(edge k2 k4)
(edge k3 k4)
(edge k3 k5)
(edge k4 k5)
(edge k4 k6)
(edge k5 k6)
(edge k5 k7)
(edge k6 k7)

;; Recursive reflexive-transitive reachability.
(= (reach $x) $x)
(= (reach $x) (match &self (edge $x $y) (reach $y)))

;; Distinct reachable set from k0 = {k0..k7}.
!(unique (reach k0))
