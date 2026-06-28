;; Propositional-calculus BACKWARD chaining at varying SOLUTION DENSITY.
;;
;; Same bounded backward chainer as pc_backward.metta, but queried with
;; specific theorems whose proof-search spaces have very different solution
;; densities -- from an axiom instance (trivially dense) through implied
;; identity and identity, down to the "absurd query" (the negation of an axiom)
;; which, in a consistent logic, has no proof (density 0). This is the axis the
;; metamath benchmark sweeps to compare materialization vs interpretation.
;;
;; Axioms/rules are constructor-wrapped facts in &self (see pc_backward.metta).
;; Independent reimplementation; no third-party source was copied.

(rule (: ax-mp (-> (Imp $a $b) $a $b)))
(ax (: ax-1 (Imp $a (Imp $b $a))))
(ax (: ax-2 (Imp (Imp $a (Imp $b $c)) (Imp (Imp $a $b) (Imp $a $c)))))
(ax (: ax-3 (Imp (Imp (Neg $a) (Neg $b)) (Imp $b $a))))
(= (fromNumber $n) (if (<= $n 0) Z (S (fromNumber (- $n 1)))))

;; Bounded backward chainer (binary modus ponens).
(= (bc $depth (: $x $a)) (match &self (ax (: $x $a)) (: $x $a)))
(= (bc (S $k) (: ($f $x1 $x2) $b))
   (match &self (rule (: $f (-> $a1 $a2 $b)))
     (let* (((: $x1 $a1) (bc $k (: $x1 $a1)))
            ((: $x2 $a2) (bc $k (: $x2 $a2))))
       (: ($f $x1 $x2) $b))))

;; Density ~1: an axiom instance, proved at depth 0.
!(bc (fromNumber 0) (: $x (Imp P (Imp Q P))))

;; impid (implied identity): provable at depth 1.
!(bc (fromNumber 1) (: $x (Imp (Imp P Q) (Imp P P))))

;; id (identity): provable at depth 2.
!(bc (fromNumber 2) (: $x (Imp P P)))

;; Absurd query (density 0): the negation of ax-1 has no proof.
!(bc (fromNumber 2) (: $x (Neg (Imp P (Imp Q P)))))
