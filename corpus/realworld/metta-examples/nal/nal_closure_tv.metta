;; NAL truth-carrying forward-chaining closure -- the valued Engine C regime.
;;
;; nal_closure.metta materializes the *structural* closure (which inheritance
;; statements are derivable). This program carries the NAL *truth value* through
;; the closure: each derived belief `(Belief <stmt> (stv f c))` records the truth
;; computed along its derivation by `Truth_Deduction` (from lib_nal). A statement
;; reachable by several paths yields several beliefs (one per path); a query
;; selects the **best-confidence** one -- the model the upstream PLN engine uses
;; (`BestConfidenceCandidate`). In-loop truth *revision* (merging the paths into
;; one belief) is deliberately out of scope here.
;;
;; Base assertions are `(Edge a b tv)`; the deductively closed, truth-carrying
;; relation is `(Belief (Inheritance a b) tv)`. Keeping base (`Edge`) distinct
;; from derived (`Belief`) is the clean idiom the reference closes to a true
;; fixpoint. The rules use the `(match BODY (... (if (not_exist HEAD) (add-atom
;; HEAD) Empty)))` shape (set-insert dedup on the whole belief), driven by
;; `rule-engine`; the truth slot is computed in the head via `let`.

!(import! &self nal_stdlib)
!(import! &self lib_nal)

;; --- inlined forward-chaining engine + negation-as-failure guard --------------
(= (not_exist $pattern) (let $s (mod-space! top) (unify $s $pattern False True)))
(= (rule-bool $rule) (case ($rule) ((Empty True) ($_ False))))
(= (rule-applicator $rules) (if-decons-expr $rules $head $tail
   (let $res (rule-bool $head) (let $recres (rule-applicator $tail) (cons-atom $res $recres))) ()))
(= (applic-checker $outs) (foldl-atom $outs True $a $b (and $a $b)))
(= (rule-engine $rules) (if (applic-checker (rule-applicator $rules)) Empty (rule-engine $rules)))

;; --- valued NAL closure rules -------------------------------------------------
;; Lift each base edge into a belief (identity truth).
(= (lift)
   (match &self (Edge $a $b $t)
      (if (not_exist (Belief (Inheritance $a $b) $t))
          (add-atom &self (Belief (Inheritance $a $b) $t)) Empty)))
;; NAL-1 deduction: extend a belief by one base edge, deducing the truth.
(= (deduce)
   (match &self (, (Belief (Inheritance $a $b) $tab) (Edge $b $c $tbc))
      (let $t (Truth_Deduction $tab $tbc)
         (if (not_exist (Belief (Inheritance $a $c) $t))
             (add-atom &self (Belief (Inheritance $a $c) $t)) Empty))))

;; --- best-confidence selection over a statement's beliefs ---------------------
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

;; --- knowledge base: a diamond so (Inheritance a d) has two paths -------------
(Edge a b (stv 1.0 0.9))
(Edge b d (stv 1.0 0.9))
(Edge a c (stv 1.0 0.8))
(Edge c d (stv 1.0 0.9))

;; --- close under the rules, then query best-confidence ------------------------
!(rule-engine (lift deduce))
;; (Inheritance a d): path a-b-d -> conf 0.81, path a-c-d -> conf 0.72; best = 0.81.
!(best-confidence (Inheritance a d))
;; Direct one-hop belief.
!(best-confidence (Inheritance a b))
