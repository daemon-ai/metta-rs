;; PROBABILISTIC backward chaining (clean-room rewrite, deterministic variant).
;;
;; A problog-flavoured backward chainer: every axiom/rule carries a probability,
;; and a proof's probability is the product of the probabilities along it. The
;; upstream experiment also samples (accept each base fact with its probability)
;; using an RNG; here we keep the *probability propagation* (which is the
;; differentiated, reproducible part) and drop the RNG sampling so the program is
;; deterministic and self-contained (no `random` module).
;;
;; KB format: (kbe (: PROB NAME RULE)) facts in &self. Independent
;; reimplementation; nothing copied.

(= (fromNumber $n) (if (<= $n 0) Z (S (fromNumber (- $n 1)))))

;; Probabilistic backward chainer (probabilities multiplied along the proof).
;; Base case.
(= (pbc $_ (: $pbl $prf $ccln))
   (match &self (kbe (: $pbl $prf $ccln)) (: $pbl $prf $ccln)))
;; Unary application.
(= (pbc (S $k) (: $pbl ($prfabs $prfarg) $ccln))
   (let* (((: $pa $prfabs (-> $prms $ccln)) (pbc $k (: $pa $prfabs (-> $prms $ccln))))
          ((: $pg $prfarg $prms) (pbc $k (: $pg $prfarg $prms)))
          ($pbl (* $pa $pg)))
     (: $pbl ($prfabs $prfarg) $ccln)))
;; Binary application.
(= (pbc (S $k) (: $pbl ($prfabs $prfarg1 $prfarg2) $ccln))
   (let* (((: $pa $prfabs (-> $prms1 $prms2 $ccln)) (pbc $k (: $pa $prfabs (-> $prms1 $prms2 $ccln))))
          ((: $p1 $prfarg1 $prms1) (pbc $k (: $p1 $prfarg1 $prms1)))
          ((: $p2 $prfarg2 $prms2) (pbc $k (: $p2 $prfarg2 $prms2)))
          ($pbl (* $pa (* $p1 $p2))))
     (: $pbl ($prfabs $prfarg1 $prfarg2) $ccln)))

;; The "smokes" knowledge base (probabilistic social influence).
(kbe (: 0.8 sa (stress ann)))
(kbe (: 0.6 iab (influences ann bob)))
(kbe (: 0.5 iah (influences ann henry)))
(kbe (: 1 ss (-> (stress $x) (smokes $x))))
(kbe (: 1 iss (-> (influences $y $x) (smokes $y) (smokes $x))))

;; Probability-weighted proofs that ann, bob, henry smoke.
!(pbc (fromNumber 3) (: $pbl $prf (smokes ann)))
!(pbc (fromNumber 3) (: $pbl $prf (smokes bob)))
!(pbc (fromNumber 3) (: $pbl $prf (smokes henry)))
