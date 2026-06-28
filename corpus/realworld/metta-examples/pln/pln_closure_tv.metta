;; PLN truth-carrying forward-chaining closure -- the valued Engine C regime,
;; confirming the same engine accelerates PLN (not just NAL).
;;
;; Source: the trueagi-io/PLN `examples/DeductionRevision.metta` knowledge base
;; (A->B, A->C, B->D, C->D; query (Inheritance A D) reachable by two paths),
;; expressed as a truth-carrying forward-chaining closure over the simpler
;; `lib_pln.metta` (the `Truth__Deduction` 5-ary formula). Each derived belief
;; `(Belief <stmt> (stv f c))` records the PLN truth computed along its
;; derivation; the query selects best-confidence among a statement's beliefs
;; (the two A->D paths both materialize; the query picks the higher-confidence
;; one). True PLN *revision* of the two paths is the deferred Stage-3 step.
;;
;; Base assertions are `(Edge a b tv)`; derived beliefs are `(Belief (Inheritance
;; a b) tv)`. We rely on `lib_pln`'s generic base rate `(= (STV $X) (stv 0.1 0.9))`
;; (no concept-specific `STV` defs), so each `(STV $c)` is single-valued and the
;; deduced truth is deterministic.

!(import! &self pln_stdlib)
!(import! &self lib_pln)

;; --- inlined forward-chaining engine + negation-as-failure guard --------------
(= (not_exist $pattern) (let $s (mod-space! top) (unify $s $pattern False True)))
(= (rule-bool $rule) (case ($rule) ((Empty True) ($_ False))))
(= (rule-applicator $rules) (if-decons-expr $rules $head $tail
   (let $res (rule-bool $head) (let $recres (rule-applicator $tail) (cons-atom $res $recres))) ()))
(= (applic-checker $outs) (foldl-atom $outs True $a $b (and $a $b)))
(= (rule-engine $rules) (if (applic-checker (rule-applicator $rules)) Empty (rule-engine $rules)))

;; --- valued PLN closure rules -------------------------------------------------
(= (lift)
   (match &self (Edge $a $b $t)
      (if (not_exist (Belief (Inheritance $a $b) $t))
          (add-atom &self (Belief (Inheritance $a $b) $t)) Empty)))
;; PLN deduction: extend a belief by one base edge, deducing the PLN truth.
(= (deduce)
   (match &self (, (Belief (Inheritance $a $b) $tab) (Edge $b $c $tbc))
      (let $t (Truth__Deduction (STV $a) (STV $b) (STV $c) $tab $tbc)
         (if (not_exist (Belief (Inheritance $a $c) $t))
             (add-atom &self (Belief (Inheritance $a $c) $t)) Empty))))

;; --- best-confidence selection ------------------------------------------------
(= (conf-of (stv $f $c)) $c)
(= (max-stv $best $rest)
   (if (== $rest ())
       $best
       (let* (($h (car-atom $rest)) ($r (cdr-atom $rest)))
             (if (> (conf-of $h) (conf-of $best))
                 (max-stv $h $r)
                 (max-stv $best $r)))))
(= (best-confidence $stmt)
   (let $cands (collapse (match &self (Belief $stmt $tv) $tv))
        (if (== $cands ())
            None
            (max-stv (car-atom $cands) (cdr-atom $cands)))))

;; --- DeductionRevision KB (diamond: A->D via B and via C) ---------------------
(Edge A B (stv 0.25 0.9))
(Edge A C (stv 0.25 0.9))
(Edge B D (stv 0.5 0.9))
(Edge C D (stv 0.5 0.9))

;; --- close, then query best-confidence ----------------------------------------
!(rule-engine (lift deduce))
!(best-confidence (Inheritance A D))
