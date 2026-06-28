;; Backward chaining with LAMBDA ABSTRACTION (clean-room rewrite).
;;
;; A curried backward chainer that, in addition to proof application, can
;; introduce lambda abstractions to discharge hypotheses -- so it constructs
;; implication proofs, not just modus-ponens chains. Bound hypotheses are named
;; by De Bruijn indices (z, (s z), ...) carried in an environment.
;;
;; ASCII encoding: lambda is (lam INDEX BODY); object implication (Imp a b);
;; proof arguments are type-annotated (: term type). The knowledge base is
;; (kbe (: NAME TYPE)) facts in &self. Independent reimplementation; nothing
;; copied.

(= (fromNumber $n) (if (<= $n 0) Z (S (fromNumber (- $n 1)))))

;; De Bruijn indices.
(: DeBruijn Type)
(: z DeBruijn)
(: s (-> DeBruijn DeBruijn))

;; List + match-over-list (the environment of bound hypotheses).
(: List (-> $a Type))
(: Nil (List $a))
(: Cons (-> $a (List $a) (List $a)))
(= (match' Nil $pattern $rewrite) (empty))
(= (match' (Cons $head $tail) $pattern $rewrite) (let $pattern $head $rewrite))
(= (match' (Cons $head $tail) $pattern $rewrite) (match' $tail $pattern $rewrite))

;; Knowledge base.
(kbe (: a A))
(kbe (: ab (Imp A B)))
(kbe (: bc (Imp B C)))
(kbe (: ModusPonens (-> (Imp $p $q) (-> $p $q))))

;; Backward chainer with environment and a current De Bruijn index.
;; Base cases: the knowledge base, or the environment.
(= (bc $env $idx $_ (: $prf $thrm)) (match &self (kbe (: $prf $thrm)) (: $prf $thrm)))
(= (bc $env $idx $_ (: $prf $thrm)) (match' $env (: $prf $thrm) (: $prf $thrm)))
;; Proof application (arguments are type-annotated).
(= (bc $env $idx (S $k) (: ($prfabs (: $prfarg $prms)) $thrm))
   (let* (((: $prfabs (-> $prms $thrm)) (bc $env $idx $k (: $prfabs (-> $prms $thrm))))
          ((: $prfarg $prms) (bc $env $idx $k (: $prfarg $prms))))
     (: ($prfabs (: $prfarg $prms)) $thrm)))
;; Proof abstraction: discharge a hypothesis to build (-> prms thrm).
(= (bc $env $idx (S $k) (: (lam $idx $prfbdy) (-> $prms $thrm)))
   (let (: $prfbdy $thrm)
     (bc (Cons (: $idx $prms) $env) (s $idx) $k (: $prfbdy $thrm))
     (: (lam $idx $prfbdy) (-> $prms $thrm))))

;; A is an axiom (depth 0).
!(assertEqual
  (bc Nil z (fromNumber 0) (: $prf A))
  (: a A))

;; B by modus ponens (depth 2).
!(assertEqual
  (bc Nil z (fromNumber 2) (: $prf B))
  (: ((ModusPonens (: ab (Imp A B))) (: a A)) B))

;; (-> A A) by lambda abstraction (depth 1): the body is the bound var or the
;; axiom a -- both inhabit A.
!(assertEqualToResult
  (bc Nil z (fromNumber 1) (: $prf (-> A A)))
  ((: (lam z a) (-> A A))
   (: (lam z z) (-> A A))))
