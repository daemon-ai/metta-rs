;; NAL in-loop truth *revision* closure -- the valued Engine C regime with
;; propagation (the faithful NARS/PLN belief-revision loop).
;;
;; nal_closure_tv.metta keeps one belief per derivation path and answers a query
;; by *best-confidence* (it discards the other paths' evidence). This program
;; instead *revises*: a statement reached by several derivations pools their
;; evidence (via `Truth_Revision` from lib_nal) into one higher-confidence
;; belief, and that revised belief feeds the deeper deductions -- in-loop
;; propagation, the truth-maintaining inference loop PLN.Query/DAS run.
;;
;; `(rb $a $c)` is the revised belief of `(Inheritance a c)`: each derivation is
;; either a base `(Edge a c tv)` (lift) or a deduction through an intermediate
;; `b` whose revised belief is computed recursively (`Truth_Deduction (rb a b)
;; tbc`); the derivations are pooled with `Truth_Revision`. The reference recurses
;; per path, re-revising the whole sub-fixpoint at each node (Fibonacci-fast ->
;; exponential); under TM-C the auto-router recognizes the idiom and computes the
;; revised-belief least fixpoint directly. Each statement here has at most two
;; derivations, so the revision fold is a single pairwise (exactly commutative)
;; combine and the routed truth matches the reference byte-for-byte.

!(import! &self nal_stdlib)
!(import! &self lib_nal)

;; --- revised-belief recursion (in-loop revision idiom) ------------------------
(= (rb-deriv $a $c) (match &self (Edge $a $c $t) $t))
(= (rb-deriv $a $c) (match &self (Edge $b $c $tbc) (Truth_Deduction (rb $a $b) $tbc)))
(= (rb $a $c)
   (let $ds (collapse (rb-deriv $a $c))
        (case $ds (( () (empty)) (($x) $x) (($x $y) (Truth_Revision $x $y))))))

;; --- DeductionRevision KB: a diamond so (Inheritance a d) has two paths --------
(Edge a b (stv 1.0 0.9))
(Edge b d (stv 1.0 0.9))
(Edge a c (stv 1.0 0.8))
(Edge c d (stv 1.0 0.9))

;; (Inheritance a d): pooled over path a-b-d and path a-c-d (revised > either).
!(rb a d)
;; Direct one-hop belief (single derivation).
!(rb a b)
