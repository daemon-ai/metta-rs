;; Curried chainers producing FULLY ANNOTATED PROOF TREES (clean-room rewrite).
;;
;; Like the curried backward/forward chainers, but every proof sub-term carries
;; its type annotation (: term type), so the result is a complete proof tree
;; (each application records the type of its argument) rather than a bare proof
;; term -- the structure a proof-tree renderer would consume.
;;
;; ASCII encoding: object implication (Imp a b); KB is (kbe (: NAME TYPE)) facts
;; in &self. Independent reimplementation; no third-party source was copied.

(= (fromNumber $n) (if (<= $n 0) Z (S (fromNumber (- $n 1)))))

(kbe (: pa A))
(kbe (: pab (Imp A B)))
(kbe (: pbc (Imp B C)))
(kbe (: ModusPonens (-> (Imp $p $q) (-> $p $q))))

;; Backward chainer with fully annotated proofs.
(= (bc $_ (: $prf $ccln)) (match &self (kbe (: $prf $ccln)) (: $prf $ccln)))
(= (bc (S $k) (: ($prfabs (: $prfarg $prms)) $ccln))
   (let* (((: $prfabs (-> $prms $ccln)) (bc $k (: $prfabs (-> $prms $ccln))))
          ((: $prfarg $prms) (bc $k (: $prfarg $prms))))
     (: ($prfabs (: $prfarg $prms)) $ccln)))

;; Forward chainer with fully annotated proofs (via the backward chainer).
(= (fc $_ (: $prf $prms)) (: $prf $prms))
(= (fc (S $k) (: $prfarg $prms))
   (let (: $prfabs (-> $prms $ccln)) (bc $k (: $prfabs (-> $prms $ccln)))
        (fc $k (: ($prfabs (: $prfarg $prms)) $ccln))))
(= (fc (S $k) (: $prfabs (-> $prms $ccln)))
   (let (: $prfarg $prms) (bc $k (: $prfarg $prms))
        (fc $k (: ($prfabs (: $prfarg $prms)) $ccln))))

;; Annotated proof trees of A, B, C.
!(assertEqual
  (bc (fromNumber 0) (: $prf A))
  (: pa A))
!(assertEqual
  (bc (fromNumber 2) (: $prf B))
  (: ((ModusPonens (: pab (Imp A B))) (: pa A)) B))
!(assertEqual
  (bc (fromNumber 3) (: $prf C))
  (: ((ModusPonens (: pbc (Imp B C))) (: ((ModusPonens (: pab (Imp A B))) (: pa A)) B)) C))

;; Forward step from pab yields the source plus its annotated MP-expansion.
!(assertEqualToResult
  (fc (fromNumber 1) (: pab (Imp A B)))
  ((: pab (Imp A B))
   (: (ModusPonens (: pab (Imp A B))) (-> A B))))
