;; ITERATIVE forward chaining (clean-room rewrite).
;;
;; A one-shot forward chainer (`fc`) reaches conclusions up to a bounded depth
;; from a source judgement, querying a rule base and a knowledge base. The
;; iterative chainer (`ifc`) wraps it: after each round it commits the new
;; conclusions back into the knowledge base (deduplicated) and re-runs, so the
;; KB grows monotonically toward its closure -- the assert/derive/assert loop.
;;
;; Encoding (ASCII, original): implication (Imp a b); the knowledge base is
;; (kbe (: PROOF PROP)) facts in &self (grown in place across rounds) and the
;; rule base is (rule (: NAME TYPE)) facts. Independent reimplementation; nothing
;; copied.

(= (fromNumber $n) (if (<= $n 0) Z (S (fromNumber (- $n 1)))))

;; Add a knowledge-base entry only if absent; add every entry of a tuple.
(= (kb-add $atom)
   (case (match &self (kbe $atom) $atom)
     (($atom ())
      (Empty (add-atom &self (kbe $atom))))))
(= (kb-add-all $atoms)
   (if (== $atoms ())
       ()
       (let* (($head (car-atom $atoms))
              ($tail (cdr-atom $atoms))
              ($dummy (kb-add $head)))
         (kb-add-all $tail))))

;; Knowledge base (grows across rounds).
(kbe (: ab (Imp A B)))
(kbe (: bc (Imp B C)))
(kbe (: a A))

;; Rule base.
(rule (: ModusPonens (-> (Imp $p $q) $p $q)))
(rule (: Deduction (-> (Imp $p $q) (Imp $q $r) (Imp $p $r))))

;; One-shot forward chainer (DTL, match-based).
(= (fc (: $prf $prms) $depth) (: $prf $prms))
(= (fc (: $prf1 $prms1) (S $k))
   (match &self (rule (: $ctor (-> $prms1 $prms2 $ccln)))
          (match &self (kbe (: $prf2 $prms2))
                 (fc (: ($ctor $prf1 $prf2) $ccln) $k))))
(= (fc (: $prf2 $prms2) (S $k))
   (match &self (rule (: $ctor (-> $prms1 $prms2 $ccln)))
          (match &self (kbe (: $prf1 $prms1))
                 (fc (: ($ctor $prf1 $prf2) $ccln) $k))))

;; Iterative forward chainer: collapse each round's conclusions into the KB.
(= (ifc $prms $depth Z) $prms)
(= (ifc $prms $depth (S $k))
   (let* (($cres (collapse (fc $prms $depth)))
          ($dummy (kb-add-all $cres)))
     (ifc (superpose $cres) $depth $k)))

;; Depth 0: the source itself.
!(assertEqual
  (fc (: a A) Z)
  (: a A))

;; Depth 1 from a: reach B via modus ponens.
!(assertEqualToResult
  (fc (: a A) (fromNumber 1))
  ((: a A)
   (: (ModusPonens ab a) B)))

;; Two iterations of one-step chaining grow the KB to include B and C.
!(ifc (: a A) (fromNumber 1) (fromNumber 2))
!(match &self (kbe $x) $x)
