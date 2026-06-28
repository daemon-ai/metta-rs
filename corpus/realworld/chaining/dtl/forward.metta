;; Generic depth-bounded typed chainer -- FORWARD direction (clean-room rewrite,
;; uncurried). Starting from a true source judgement (: PROOF TYPE), apply the
;; binary combinators to reach new conclusions up to a bounded depth. The base
;; case returns the source itself; each recursive step combines the running
;; conclusion with any compatible premise drawn from the knowledge base.
;;
;; Knowledge-base entries are (kbe (: NAME TYPE)) facts in &self. Independent
;; reimplementation; no third-party source was copied.

(= (fromNumber $n) (if (<= $n 0) Z (S (fromNumber (- $n 1)))))

;; Knowledge base: base functions + the two combinators.
(kbe (: f (-> Number String)))
(kbe (: g (-> String Bool)))
(kbe (: h (-> Bool Number)))
(kbe (: i (-> String Number Bool)))
(kbe (: Comp (-> (-> $b $c) (-> $a $b) (-> $a $c))))
(kbe (: Bird (-> (-> $c $d) (-> $a $b $c) (-> $a $b $d))))

;; Base case: a source judgement is its own conclusion.
(= (fc $depth (: $proof $premise)) (: $proof $premise))
;; Recursive steps: the running judgement is the first or the second premise of
;; a binary combinator; draw the other premise from the knowledge base.
(= (fc (S $k) (: $proof1 $premise1))
   (let* (((: $ructor (-> $premise1 $premise2 $conclusion)) (match &self (kbe $a) $a))
          ((: $proof2 $premise2) (match &self (kbe $a) $a)))
     (fc $k (: ($ructor $proof1 $proof2) $conclusion))))
(= (fc (S $k) (: $proof2 $premise2))
   (let* (((: $ructor (-> $premise1 $premise2 $conclusion)) (match &self (kbe $a) $a))
          ((: $proof1 $premise1) (match &self (kbe $a) $a)))
     (fc $k (: ($ructor $proof1 $proof2) $conclusion))))

;; One forward step from g: (Comp g f) : Number -> Bool is reachable.
!(fc (S Z) (: g (-> String Bool)))
