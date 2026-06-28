;; CURRIED backward and forward chaining (clean-room rewrite).
;;
;; The same proof search as the uncurried DTL chainer, but rules are curried:
;; an n-ary rule is a nest of unary arrows, so rules can be *partially applied*
;; (a proof abstraction). This is the representation the inference-control
;; experiments build on. The forward chainer is expressed in terms of the
;; backward chainer (it unfolds rules backward to step forward).
;;
;; KB: ax_a : A, ax_ab : A=>B, ax_bc : B=>C, plus curried modus ponens, stored
;; as (kbe (: NAME TYPE)) facts in &self. `Imp` is an object-level implication
;; symbol (distinct from the MeTTa `->` arrow type). Independent reimplementation;
;; no third-party source was copied.

(= (fromNumber $n) (if (<= $n 0) Z (S (fromNumber (- $n 1)))))

(kbe (: ax_a A))
(kbe (: ax_ab (Imp A B)))
(kbe (: ax_bc (Imp B C)))
(kbe (: ModusPonens (-> (Imp $p $q) (-> $p $q))))

;; Curried backward chainer.
(= (bc (: $prf $ccln) $_) (match &self (kbe (: $prf $ccln)) (: $prf $ccln)))
(= (bc (: ($prfabs $prfarg) $ccln) (S $k))
   (let* (((: $prfabs (-> $prms $ccln)) (bc (: $prfabs (-> $prms $ccln)) $k))
          ((: $prfarg $prms) (bc (: $prfarg $prms) $k)))
     (: ($prfabs $prfarg) $ccln)))

;; A is an axiom (depth 0); B needs one MP; C needs two.
!(assertEqual
  (bc (: $prf A) (fromNumber 0))
  (: ax_a A))
!(assertEqual
  (bc (: $prf B) (fromNumber 2))
  (: ((ModusPonens ax_ab) ax_a) B))
!(assertEqual
  (bc (: $prf C) (fromNumber 3))
  (: ((ModusPonens ax_bc) ((ModusPonens ax_ab) ax_a)) C))

;; Curried forward chainer (expressed via the backward chainer).
(= (fc $_ (: $prf $prms)) (: $prf $prms))
(= (fc (S $k) (: $prfarg $prms))
   (let (: $prfabs (-> $prms $ccln)) (bc (: $prfabs (-> $prms $ccln)) $k)
     (fc $k (: ($prfabs $prfarg) $ccln))))
(= (fc (S $k) (: $prfabs (-> $prms $ccln)))
   (let (: $prfarg $prms) (bc (: $prfarg $prms) $k)
     (fc $k (: ($prfabs $prfarg) $ccln))))

;; One forward step from ab reaches the partial application (ModusPonens ab).
!(assertEqualToResult
  (fc (fromNumber 1) (: ax_ab (Imp A B)))
  ((: ax_ab (Imp A B))
   (: (ModusPonens ax_ab) (-> A B))))
