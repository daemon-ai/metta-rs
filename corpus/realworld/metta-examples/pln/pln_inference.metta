;; PLN (Probabilistic Logic Networks) inference, adapted for the metta-rs corpus.
;;
;; Source: the PLN example + ruletest programs from trueagi-io/PLN
;; (`examples/DeductionRevision.metta`, `examples/Smokes.metta`,
;; `ruletests/{inversion,equivalenceToImplication,memberDeductionA,
;; evaluationImplicationRuleA,transitiveSimilarity}.metta`). Those drive a heavy
;; priority-queue forward-chainer (`PLN.Query`/`PLN.Derive`) behind a network
;; `git-import!`. This port keeps the *logic* of the examples -- the knowledge
;; base and the queries -- and applies it with the lighter single-step `|~`
;; operator from the simpler `lib_pln.metta` (truth formulas + `|~pln` rules,
;; the same shape as the NAL port). Every `|~pln` rule the library defines is
;; exercised by at least one `!`-bang below.
;;
;; `|~` returns the deduplicated set of all conclusions derivable from two
;; premises under every PLN rule, each with a computed PLN truth `(stv s c)`.
;; Note: `lib_pln` ships a generic base-rate `(= (STV $X) (stv 0.1 0.9))` that
;; overlaps the concept-specific `(= (STV A) ..)` defs below, so the syllogistic
;; rules legitimately return several truth variants (upstream PLN behavior).

!(import! &self pln_stdlib)
!(import! &self lib_pln)

;; Concept base rates: `lib_pln` already provides a generic forward declaration
;; `(= (STV $X) (stv 0.1 0.9))` that the syllogistic truth formulas read via
;; `(STV $Concept)`. We deliberately do NOT add concept-specific `(STV ..)` defs:
;; because `(STV A)` would then match BOTH the specific and the generic equation,
;; every deduction/induction/abduction/transitive-similarity step would fan out
;; over the cross-product of base-rate variants (8x per 3-concept rule), which is
;; upstream-correct but turns this example into a multi-second workload. Using the
;; single generic base rate keeps each rule's truth computation deterministic.

;; ===========================================================================
;; DeductionRevision.metta: query (Inheritance A D) over KB A->B,A->C,B->D,C->D
;; via two deduction paths, then revise the two estimates.
;; ===========================================================================

;; Deduction path 1 (Inheritance, SyllogisticRuleGuard): A->B->D.
!(|~ ((Inheritance A B) (stv 0.25 0.9))
     ((Inheritance B D) (stv 0.5 0.9)))

;; Deduction path 2: A->C->D.
!(|~ ((Inheritance A C) (stv 0.25 0.9))
     ((Inheritance C D) (stv 0.5 0.9)))

;; Revision: combine two independent (Inheritance A D) estimates.
!(|~ ((Inheritance A D) (stv 0.125 0.2737))
     ((Inheritance A D) (stv 0.125 0.2737)))

;; ===========================================================================
;; Syllogistic family on the SAME premise pair (Induction / Abduction)
;; ===========================================================================

;; Induction: shared subject (Inheritance C A),(Inheritance C B) |- (Inheritance A B).
!(|~ ((Inheritance C A) (stv 0.3 0.9))
     ((Inheritance C B) (stv 0.6 0.9)))

;; Abduction: shared predicate (Inheritance A C),(Inheritance B C) |- (Inheritance A B).
!(|~ ((Inheritance A C) (stv 0.3 0.9))
     ((Inheritance B C) (stv 0.6 0.9)))

;; Deduction over Implication links (guard also allows Implication).
!(|~ ((Implication A B) (stv 0.8 0.9))
     ((Implication B C) (stv 0.7 0.9)))

;; ===========================================================================
;; Modus Ponens / Symmetric Modus Ponens
;; ===========================================================================

;; Modus Ponens: A and (Implication A B) |- B.
!(|~ (A (stv 1.0 0.9))
     ((Implication A B) (stv 0.6 0.9)))

;; Symmetric Modus Ponens (Similarity passes SymmetricModusPonensRuleGuard):
;;   A and (Similarity A B) |- B.
!(|~ (A (stv 1.0 0.9))
     ((Similarity A B) (stv 0.7 0.9)))

;; ===========================================================================
;; Single-premise structural rules
;; ===========================================================================

;; inversion.metta: Inheritance inversion <A --> B>  |-  <B --> A>.
!(|~ ((Inheritance A B) (stv 0.3 0.9)))

;; Implication inversion <A => B>  |-  <B => A>.
!(|~ ((Implication A B) (stv 0.3 0.9)))

;; Negation elimination: (Not A)  |-  A.
!(|~ ((Not A) (stv 0.2 0.9)))

;; equivalenceToImplication.metta: <A <=> B>  |-  implications both directions.
!(|~ ((Equivalence A B) (stv 0.99 0.9)))

;; ===========================================================================
;; transitiveSimilarity.metta + Evaluation/Member rules
;; ===========================================================================

;; Transitive similarity: (Similarity A B),(Similarity B C) |- (Similarity A C).
!(|~ ((Similarity A B) (stv 0.8 0.9))
     ((Similarity B C) (stv 0.7 0.9)))

;; Evaluation via predicate inheritance (Smokes.metta style):
;;   (Evaluation (Predicate smokes) (List (Concept Bob)))
;;   and (Inheritance (Concept Anna) (Concept Bob)) |- evaluation for Anna.
!(|~ ((Evaluation (Predicate smokes) (List (Concept Bob))) (stv 0.7 0.9))
     ((Inheritance (Concept Anna) (Concept Bob)) (stv 0.8 0.9)))

;; evaluationImplicationRuleA.metta:
;;   (Evaluation P Q),(Implication P R) |- (Evaluation R Q).
!(|~ ((Evaluation A B) (stv 0.7 0.9))
     ((Implication A C) (stv 0.6 0.9)))

;; memberDeductionA.metta: (Member A B),(Inheritance B C) |- (Member A C).
!(|~ ((Member A B) (stv 0.9 0.9))
     ((Inheritance B C) (stv 0.6 0.9)))
