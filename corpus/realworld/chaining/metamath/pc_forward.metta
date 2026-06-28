;; Propositional-calculus FORWARD chaining (clean-room rewrite).
;;
;; Generates all proof terms (and the theorems they prove) reachable by modus
;; ponens from the three Lukasiewicz axioms, up to a fixed depth. This is the
;; "full forward chaining" workload: a dense, materialization-friendly search
;; whose result set grows fast with depth.
;;
;; Encoding (ASCII, original): implication (Imp a b), negation (Neg a). The
;; growing solution set lives in &self as (belief (: PROOF PROP)) facts; the
;; rule base is a (rule (: NAME TYPE)) fact. Using &self (not a bind! named
;; space) keeps the growth visible to both the reference and the tiered reducer.
;; Independent reimplementation; no third-party source was copied.

;; Rule base: modus ponens.
(rule (: ax-mp (-> (Imp $a $b) $a $b)))

;; Solution set seeded with the axioms.
(belief (: ax-1 (Imp $a (Imp $b $a))))
(belief (: ax-2 (Imp (Imp $a (Imp $b $c)) (Imp (Imp $a $b) (Imp $a $c)))))
(belief (: ax-3 (Imp (Imp (Neg $a) (Neg $b)) (Imp $b $a))))

;; One binary forward step: combine two beliefs through a rule whose type is
;; (-> premise1 premise2 conclusion).
(= (fstep (: $x1 $a1) (: $x2 $a2))
   (match &self (rule (: $f (-> $a1 $a2 $b))) (: ($f $x1 $x2) $b)))

;; Apply a forward step over every ordered pair of beliefs in the solution set.
(= (fwave)
   (fstep (match &self (belief (: $x1 $a1)) (: $x1 $a1))
          (match &self (belief (: $x2 $a2)) (: $x2 $a2))))

;; Run one wave and fold its conclusions back into the solution set.
(= (grow)
   (let $new (collapse (fwave))
     (let $one (superpose $new) (add-atom &self (belief $one)))))

;; Depth-2 forward closure (kept small so the gate runs fast; the taxonomy
;; generator parameterizes depth for the scaling curve).
!(grow)
!(grow)

;; The generated proofs/theorems.
!(match &self (belief $b) $b)
