;; Propositional-calculus BACKWARD chaining (clean-room rewrite).
;;
;; Enumerates proof terms for theorems up to a bounded depth, goal-directed: a
;; modus-ponens conclusion is reduced to its two premises and each is proved
;; recursively, bottoming out when a goal unifies with an axiom. This is the
;; "full backward chaining" workload (every theorem provable within the depth).
;;
;; Encoding (ASCII, original): implication (Imp a b), negation (Neg a). Axioms
;; and rules are constructor-wrapped facts in the module space &self -- (ax ..)
;; and (rule ..) -- so the proof search never matches the program's own (= ..)
;; rules or (: ..) declarations. Independent reimplementation; nothing copied.

;; Rule base: modus ponens.
(rule (: ax-mp (-> (Imp $a $b) $a $b)))

;; Axiom base: the three Lukasiewicz axioms.
(ax (: ax-1 (Imp $a (Imp $b $a))))
(ax (: ax-2 (Imp (Imp $a (Imp $b $c)) (Imp (Imp $a $b) (Imp $a $c)))))
(ax (: ax-3 (Imp (Imp (Neg $a) (Neg $b)) (Imp $b $a))))

;; Peano depth from a number.
(= (fromNumber $n) (if (<= $n 0) Z (S (fromNumber (- $n 1)))))

;; Backward chainer over the (curried-as-binary) modus-ponens rule.
;; Base case: the goal unifies with an axiom (allowed at any depth).
(= (bc $depth (: $x $a)) (match &self (ax (: $x $a)) (: $x $a)))
;; Recursive step: prove a binary modus-ponens conclusion by proving its premises.
(= (bc (S $k) (: ($f $x1 $x2) $b))
   (match &self (rule (: $f (-> $a1 $a2 $b)))
     (let* (((: $x1 $a1) (bc $k (: $x1 $a1)))
            ((: $x2 $a2) (bc $k (: $x2 $a2))))
       (: ($f $x1 $x2) $b))))

;; Full enumeration of all proofs/theorems up to depth 1.
!(bc (fromNumber 1) (: $x $a))
