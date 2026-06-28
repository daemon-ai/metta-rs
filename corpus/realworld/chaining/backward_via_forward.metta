;; BACKWARD-VIA-FORWARD chaining + SIZE-bounded search (clean-room rewrite).
;;
;; Two ideas from the metamath emulation experiment:
;;
;; 1. A backward chainer bounded by proof *size* (`obc`) rather than depth. Size
;;    is a finer search-space parameter: leaves (axioms) and internal nodes both
;;    cost 1, and an n-ary rule needs 1 + arity, so the budget tracks the actual
;;    proof rather than its height -- a much tighter control than depth.
;;
;; 2. Emulating backward chaining by FORWARD chaining (`bfc`): seed the forward
;;    chainer with the identity judgement (: id (-> a a)) and let it expand
;;    abstractions forward, which explores (an isomorphic copy of) the backward
;;    search space.
;;
;; ASCII encoding: implication (Imp a b), negation (Neg a), modus ponens mp.
;; Independent reimplementation; no third-party source was copied.

(: Nat Type)
(: Z Nat)
(: S (-> Nat Nat))
(: fromNumber (-> Number Nat))
(= (fromNumber $n) (if (<= $n 0) Z (S (fromNumber (- $n 1)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;; Size-bounded backward chainer (over PC)  ;;
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;; Axioms cost size 1; an mp application costs 1 + the two sub-proof sizes.
(= (obc-gtz $s (: ax-1 (Imp $p (Imp $q $p))))
   (MkSized 1 (: ax-1 (Imp $p (Imp $q $p)))))
(= (obc-gtz $s (: ax-2 (Imp (Imp $p (Imp $q $r)) (Imp (Imp $p $q) (Imp $p $r)))))
   (MkSized 1 (: ax-2 (Imp (Imp $p (Imp $q $r)) (Imp (Imp $p $q) (Imp $p $r))))))
(= (obc-gtz $s (: ax-3 (Imp (Imp (Neg $p) (Neg $q)) (Imp $q $p))))
   (MkSized 1 (: ax-3 (Imp (Imp (Neg $p) (Neg $q)) (Imp $q $p)))))
(= (obc-gtz $s (: (mp $f $x) $b))
   (if (< 2 $s)
       (let* (((MkSized $fs (: $f (Imp $a $b))) (obc (- $s 2) (: $f (Imp $a $b))))
              ((MkSized $xs (: $x $a)) (obc (- (- $s 1) $fs) (: $x $a))))
         (MkSized (+ (+ $fs $xs) 1) (: (mp $f $x) $b)))
       (empty)))
(= (obc $s (: $x $a))
   (if (< 0 $s) (obc-gtz $s (: $x $a)) (empty)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;; Backward chaining emulated by forward  ;;
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;; Modus ponens as a (rule (: NAME TYPE)) fact in &self.
(rule (: mp (-> (Imp $a $b) (-> $a $b))))

;; One forward step: apply a rule either to an argument or to an abstraction.
(= (fc-step (: $x $a)) (match &self (rule (: $f (-> $a $b))) (: ($f $x) $b)))
(= (fc-step (: $f (-> $a $b))) (match &self (rule (: $x $a)) (: ($f $x) $b)))
;; Iterated forward chaining toward a target, growing the proof each step.
(= (fc $depth (: $tx $ta) (: $x $a)) (let (: $x $a) (: $tx $ta) (: $x $a)))
(= (fc (S $k) (: $tx $ta) (: $x $a))
   (fc $k (: $tx $ta) (fc-step (: $x $a))))
;; Backward via forward: seed with the identity judgement.
(= (bfc $depth (: $x $a)) (fc $depth (: $x $a) (: id (-> $a $a))))

;; Enumerate all proofs up to size 1, 3, 5 (the size-bounded search).
!(obc 1 (: $x $a))
!(obc 3 (: $x $a))
!(obc 5 (: $x $a))

;; Backward-via-forward expansion of the identity seed (depth 2).
!(bfc (fromNumber 2) (: $x $a))
