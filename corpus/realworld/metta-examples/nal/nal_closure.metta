;; NAL forward-chaining closure -- the Engine C (relational) acceleration regime.
;;
;; Single-step `|-` (see nal_inference.metta) is irreducibly nondeterministic and
;; deopts to the reference. Real NAL reasoning, however, is forward chaining: a
;; knowledge base of judgements is closed under the inference rules to a fixpoint.
;; That closure is a *relational materialization* -- exactly the idiom the tiered
;; reducer's auto-router recognizes and runs set-at-a-time in MORK (Engine C),
;; instead of the reference's per-match forward chaining.
;;
;; The rules use the `(match &self BODY (if (not_exist HEAD) (add-atom &self HEAD)
;; Empty))` shape (negation-as-failure dedup => the derived relation is a set),
;; driven by `rule-engine` to a fixpoint. Both are inlined (no network import),
;; copied from the corpus `very_simple_inference_engine`/`not_exist`.
;;
;; Base assertions use `Inh`/`Sim`/`Impl`; the deductively closed relations are
;; `Inheritance`/`Similarity`/`Implication`. Keeping the derived relation distinct
;; from the base is the clean set-materialization idiom the reference closes to a
;; true fixpoint (an in-place self-relation only does one round). The closure
;; exercised is the *structural* NAL closure (which statements are derivable):
;; NAL-1 inheritance deduction (transitivity), NAL-2 similarity symmetry, and
;; NAL-5 implication transitivity. Truth-value revision over the derived set is a
;; separate (Engine C Stage 3 / aggregation) concern.

;; --- inlined forward-chaining engine + negation-as-failure guard --------------
(= (not_exist $pattern) (let $s (mod-space! top) (unify $s $pattern False True)))
(= (rule-bool $rule) (case ($rule) ((Empty True) ($_ False))))
(= (rule-applicator $rules) (if-decons-expr $rules $head $tail
   (let $res (rule-bool $head) (let $recres (rule-applicator $tail) (cons-atom $res $recres))) ()))
(= (applic-checker $outs) (foldl-atom $outs True $a $b (and $a $b)))
(= (rule-engine $rules) (if (applic-checker (rule-applicator $rules)) Empty (rule-engine $rules)))

;; --- NAL closure rules (structural; set-insert via not_exist) ------------------
;; NAL-1: inheritance deduction.  lift base edges, then transitivity.
(= (inh1)
   (match &self (Inh $a $b)
      (if (not_exist (Inheritance $a $b)) (add-atom &self (Inheritance $a $b)) Empty)))
(= (inh2)
   (match &self (, (Inheritance $a $z) (Inh $z $b))
      (if (not_exist (Inheritance $a $b)) (add-atom &self (Inheritance $a $b)) Empty)))
;; NAL-2: similarity is symmetric.  lift base pairs, then both orientations.
(= (sim1)
   (match &self (Sim $a $b)
      (if (not_exist (Similarity $a $b)) (add-atom &self (Similarity $a $b)) Empty)))
(= (sim2)
   (match &self (Sim $a $b)
      (if (not_exist (Similarity $b $a)) (add-atom &self (Similarity $b $a)) Empty)))
;; NAL-5: implication is transitive.  lift base edges, then transitivity.
(= (impl1)
   (match &self (Impl $a $b)
      (if (not_exist (Implication $a $b)) (add-atom &self (Implication $a $b)) Empty)))
(= (impl2)
   (match &self (, (Implication $a $z) (Impl $z $b))
      (if (not_exist (Implication $a $b)) (add-atom &self (Implication $a $b)) Empty)))

;; --- knowledge base (base assertions) -----------------------------------------
;; An inheritance taxonomy (penguin/bird/animal + a sibling branch).
(Inh pingu penguin)
(Inh penguin bird)
(Inh bird animal)
(Inh animal organism)
(Inh robin bird)
(Inh sparrow bird)
;; A similarity pair.
(Sim dog wolf)
;; An implication chain.
(Impl rain wet)
(Impl wet slippery)
(Impl slippery danger)

;; --- close the knowledge base under the rules ---------------------------------
!(rule-engine (inh1 inh2 sim1 sim2 impl1 impl2))

;; --- query the materialized closure -------------------------------------------
;; All ancestors of pingu (pingu->penguin->bird->animal->organism).
!(match &self (Inheritance pingu $x) $x)
;; The symmetric similarity.
!(match &self (Similarity wolf $x) $x)
;; All consequences reachable from rain.
!(match &self (Implication rain $x) $x)
