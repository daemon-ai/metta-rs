;; Generic depth-bounded typed (Curry-Howard) chainer -- BACKWARD synthesis
;; (clean-room rewrite, uncurried).
;;
;; `synthesize` enumerates well-typed programs, up to a maximum depth, that
;; inhabit a queried type over a small knowledge base of base functions plus two
;; composition combinators. The same operator does backward chaining, forward
;; chaining, type checking and type inference depending on how grounded the query
;; is -- here we exercise type inhabitation and inference.
;;
;; Encoding (ASCII, original): knowledge-base entries are constructor-wrapped
;; facts (kbe (: NAME TYPE)) in &self, so the search never matches the program's
;; own rules/declarations and both backends see the same KB. Independent
;; reimplementation of typed depth-bounded synthesis; nothing copied.

(= (fromNumber $n) (if (<= $n 0) Z (S (fromNumber (- $n 1)))))

;; Knowledge base: base functions + two combinators (compose and blackbird).
(kbe (: f (-> Number String)))
(kbe (: g (-> String Bool)))
(kbe (: h (-> Bool Number)))
(kbe (: i (-> String Number Bool)))
(kbe (: Comp (-> (-> $b $c) (-> $a $b) (-> $a $c))))
(kbe (: Bird (-> (-> $c $d) (-> $a $b $c) (-> $a $b $d))))

;; Nullary rule (axiom): the query is already in the knowledge base.
(= (synthesize $depth $query) (match &self (kbe $query) $query))
;; Unary rule.
(= (synthesize (S $k) $query)
   (let* (((: $ructor (-> $premise $conclusion)) (match &self (kbe $a) $a))
          ((: ($ructor $proof) $conclusion) $query)
          ((: $proof $premise) (synthesize $k (: $proof $premise))))
     $query))
;; Binary rule.
(= (synthesize (S $k) $query)
   (let* (((: $ructor (-> $premise1 $premise2 $conclusion)) (match &self (kbe $a) $a))
          ((: ($ructor $proof1 $proof2) $conclusion) $query)
          ((: $proof1 $premise1) (synthesize $k (: $proof1 $premise1)))
          ((: $proof2 $premise2) (synthesize $k (: $proof2 $premise2))))
     $query))

;; Depth 0: the base function from Number to String is f.
!(assertEqual
  (synthesize Z (: $term (-> Number String)))
  (: f (-> Number String)))

;; Depth 1: the blackbird of h and i types String,Number -> Number.
!(assertEqual
  (synthesize (S Z) (: $term (-> String Number Number)))
  (: (Bird h i) (-> String Number Number)))

;; Depth 1: the only Number->Bool of depth 1 is the composition (Comp g f).
!(assertEqual
  (synthesize (S Z) (: $term (-> Number Bool)))
  (: (Comp g f) (-> Number Bool)))

;; Type inference: given the term, infer its type at depth 1.
!(assertEqual
  (synthesize (S Z) (: (Comp g f) $type))
  (: (Comp g f) (-> Number Bool)))
