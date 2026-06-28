;; SUBTYPING via typed synthesis (clean-room rewrite).
;;
;; A generic depth-bounded synthesizer (`synthesize`) is driven by a subtyping
;; rule base (reflexivity, transitivity, contra/co-variant function subtyping,
;; implicit and explicit coercion) over a small ontology (Cat <: Mammal <:
;; Animal <: Physical). The same operator checks subtyping, coerces terms, and
;; finds functions applicable up the subtype chain.
;;
;; `<:` is the subtyping relation, `->` the MeTTa arrow. Knowledge and rule
;; bases are nullary functions returning a superposition. Independent
;; reimplementation; no third-party source was copied.

(: Nat Type)
(: Z Nat)
(: S (-> Nat Nat))
(: fromNumber (-> Number Nat))
(= (fromNumber $n) (if (<= $n 0) Z (S (fromNumber (- $n 1)))))

;; Generic synthesizer over nullary kb/rb functions.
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

;; Subtyping rule base.
(= (rb) (superpose ((: STRefl (<: $T $T))
                    (: STTrans (-> (<: $S $T) (<: $T $U) (<: $S $U)))
                    (: STFnTy (-> (<: $T1 $S1) (<: $S2 $T2) (<: (-> $S1 $S2) (-> $T1 $T2))))
                    (: STImplCoer (-> (<: $S $T) (: $t $S) (: $t $T)))
                    (: coerce (-> (<: $S $T) $S $T)))))

;; Ontology + a couple of explicit coercions/typings.
(= (kb) (superpose ((: STRefl (<: $T $T))
                    (: CM (<: Cat Mammal))
                    (: MA (<: Mammal Animal))
                    (: AP (<: Animal Physical))
                    (: felix Cat)
                    (: weigh (-> Physical Weight))
                    (: fC (: felix Cat))
                    (: wPW (: weigh (-> Physical Weight))))))

;; felix is a Cat (axiom, depth 0).
!(assertEqual
  (synthesize (: $proof (: felix Cat)) kb rb Z)
  (: fC (: felix Cat)))

;; A function to weigh something Physical (axiom, depth 0).
!(assertEqual
  (synthesize (: $fun (-> Physical Weight)) kb rb (fromNumber 0))
  (: weigh (-> Physical Weight)))

;; Cat <: Mammal directly, and Cat <: Animal transitively (depth 1 and 2).
!(synthesize (: $proof (<: Cat Mammal)) kb rb (fromNumber 1))
!(synthesize (: $proof (<: Cat Animal)) kb rb (fromNumber 2))
