;; Program/proof SYNTHESIS over a typed knowledge base (clean-room rewrite).
;;
;; The generic `synthesize` operator enumerates well-typed proof terms that
;; inhabit a queried type, up to a depth, given a knowledge base (axioms) and a
;; rule base, both as nullary functions returning a superposition. Here the
;; types are NAL-style inheritance judgements closed under a transitivity rule,
;; so synthesis discovers the derivation chain proving an inheritance.
;;
;; Independent reimplementation; no third-party source was copied.

(: Nat Type)
(: Z Nat)
(: S (-> Nat Nat))
(: fromNumber (-> Number Nat))
(= (fromNumber $n) (if (<= $n 0) Z (S (fromNumber (- $n 1)))))

;; Generic synthesizer (nullary axiom + unary + binary rules).
(= (synthesize $query $kb $rb $depth) (let $query ($kb) $query))
(= (synthesize $query $kb $rb (S $k))
   (let* (((: $ructor (-> $premise $conclusion)) ($rb))
          ((: ($ructor $proof) $conclusion) $query)
          ((: $proof $premise) (synthesize (: $proof $premise) $kb $rb $k)))
     $query))
(= (synthesize $query $kb $rb (S $k))
   (let* (((: $ructor (-> $premise1 $premise2 $conclusion)) ($rb))
          ((: ($ructor $proof1 $proof2) $conclusion) $query)
          ((: $proof1 $premise1) (synthesize (: $proof1 $premise1) $kb $rb $k))
          ((: $proof2 $premise2) (synthesize (: $proof2 $premise2) $kb $rb $k)))
     $query))

;; Axiom base: an inheritance chain cat -> mammal -> animal -> living.
(= (kb) (superpose ((: ic (Inheritance cat mammal))
                    (: im (Inheritance mammal animal))
                    (: ia (Inheritance animal living)))))
;; Rule base: inheritance is transitive.
(= (rb) (superpose ((: Deduction (-> (Inheritance $x $y) (Inheritance $y $z) (Inheritance $x $z))))))

;; cat is an axiom-level mammal (depth 0).
!(assertEqual
  (synthesize (: $proof (Inheritance cat mammal)) kb rb Z)
  (: ic (Inheritance cat mammal)))

;; cat is an animal by one transitive deduction (depth 1).
!(assertEqual
  (synthesize (: $proof (Inheritance cat animal)) kb rb (fromNumber 1))
  (: (Deduction ic im) (Inheritance cat animal)))

;; cat is living by two-step deduction (depth 2): the search finds both
;; left- and right-associated derivations.
!(synthesize (: $proof (Inheritance cat living)) kb rb (fromNumber 2))
