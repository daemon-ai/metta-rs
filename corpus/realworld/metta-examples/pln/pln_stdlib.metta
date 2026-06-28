;; Helper prelude for the vendored PLN library (corpus adaptations).
;;
;; `lib_pln.metta` is the hyperon-experimental PLN truth-function + inference-rule
;; port. To run it self-contained under the reference interpreter the corpus
;; loads (corelib/stdlib only, no network `git-import!`), it needs a few small
;; additions, kept here so the library file stays close to upstream:
;;
;;  1. Binary numeric `min`/`max` (corelib ships only `min-atom`/`max-atom`),
;;     used by `Truth__Revision`.
;;  2. `(empty)` catch-alls for the rule head `|~pln`, so a premise pair (or
;;     single premise) matching no rule reduces to `(empty)` (removed) instead of
;;     a stuck `(|~pln ...)` term; the operator then returns only real
;;     conclusions.
;;  3. A single-premise operator variant `(|~ $a)` mirroring the two-premise `|~`
;;     in the library, for the structural rules that take one premise (inversion,
;;     equivalence-to-implication, negation elimination). The `let`-forced
;;     `collapse` is required because `unique-atom` does not pre-evaluate its
;;     argument in this interpreter.
;;  4. `False` fallbacks for the rule guards. `SyllogisticRuleGuard` /
;;     `SymmetricModusPonensRuleGuard` are only defined `True` for specific link
;;     types; for any other type the guard is otherwise undefined, leaving a stuck
;;     `(if (Guard ...) ...)` term. The fallback makes those guards reduce to
;;     `False`, so the rule's `(empty)` branch is taken and vanishes.

(= (min $a $b) (if (< $a $b) $a $b))
(= (max $a $b) (if (> $a $b) $a $b))

(= (|~pln $a $b) (empty))
(= (|~pln $a) (empty))

(= (|~ $a) (let $c (collapse (|~pln $a)) (unique-atom $c)))

(= (SyllogisticRuleGuard $x) False)
(= (SymmetricModusPonensRuleGuard $x) False)
