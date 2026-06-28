;; Helper prelude for the vendored NAL library (corpus adaptations).
;;
;; `lib_nal.metta` is the hyperon-experimental NAL port. To run it self-contained
;; under the reference interpreter the corpus loads (corelib/stdlib only, no
;; network `git-import!` of `lib_import`), it needs three small additions, all
;; kept here so the library file stays close to upstream:
;;
;;  1. Binary numeric `min`/`max` (the corelib ships only `min-atom`/`max-atom`),
;;     used by `Truth_Revision`.
;;  2. `(empty)` catch-alls for the rule heads `|-nal`/`|-nal7`. A premise pair
;;     (or single premise) that matches no inference rule otherwise reduces to a
;;     stuck `(|-nal ...)` term; the catch-all makes it reduce to `(empty)`, which
;;     is removed, so the operators return only real conclusions. (Each catch-all
;;     also fires for matching inputs, but its `(empty)` branch simply vanishes.)
;;  3. Single-premise operator variants `(|- $a)` / `(|-t $a)`, mirroring the
;;     two-premise `|-`/`|-t` in the library, so the structural rules that take
;;     one premise (NAL-2 symmetry, NAL-3 decomposition, negation, ...) can be
;;     invoked the same way. The `let`-forced `collapse` is required because
;;     `unique-atom` does not pre-evaluate its argument in this interpreter.

(= (min $a $b) (if (< $a $b) $a $b))
(= (max $a $b) (if (> $a $b) $a $b))

(= (|-nal $a $b) (empty))
(= (|-nal $a) (empty))
(= (|-nal7 $a $b) (empty))
(= (|-nal7 $a) (empty))

(= (|- $a) (let $c (collapse (|-nal $a)) (unique-atom $c)))
(= (|-t $a) (let $c (collapse (|-nal7 $a)) (unique-atom $c)))
