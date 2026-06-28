;; MODAL (doxastic) logic via context-switching backward chaining (clean-room
;; rewrite). The chainer can enter the context of an agent's beliefs, reason
;; inside it, then export the conclusion back to the universal context. A belief
;; (Bel c x) is projected into the agent's context as (proj prf) : x; a proof
;; built there is reflected back with the dox constructor: (dox c prf) : (Bel c x).
;;
;; ASCII encoding: belief Bel, projection proj, reflection dox, composition Comp.
;; The universal-context knowledge base is (kbe (: NAME TYPE)) facts in &self.
;; Independent reimplementation; no third-party source copied.

(= (fromNumber $n) (if (<= $n 0) Z (S (fromNumber (- $n 1)))))

;; List + right fold + match-over-list.
(: List (-> $a Type))
(: Nil (List $a))
(: Cons (-> $a (List $a) (List $a)))
(= (foldr $f $i $xs)
   (if (== $xs ())
       $i
       (let* (($h (car-atom $xs)) ($t (cdr-atom $xs)) ($ft (foldr $f $i $t)))
         ($f $h $ft))))
(= (match' Nil $pattern $rewrite) (empty))
(= (match' (Cons $head $tail) $pattern $rewrite) (let $pattern $head $rewrite))
(= (match' (Cons $head $tail) $pattern $rewrite) (match' $tail $pattern $rewrite))

;; Universal-context knowledge base.
(kbe (: fm (-> Flat Mathematics)))
(kbe (: bjef (Bel John (-> Earth Flat))))
(kbe (: bjmd (Bel John (-> Mathematics Divine))))
(kbe (: Comp (-> (-> $b $c) (-> $a $b) (-> $a $c))))

;; Backward chainer with an environment (the current agent context).
;; Base cases: the knowledge base, or the environment.
(= (bc $env $_ (: $prf $thrm)) (match &self (kbe (: $prf $thrm)) (: $prf $thrm)))
(= (bc $env $_ (: $prf $thrm)) (match' $env (: $prf $thrm) (: $prf $thrm)))
;; Recursive step: unary proof application.
(= (bc $env (S $k) (: ($prfabs $prfarg) $thrm))
   (let* (((: $prfabs (-> $prms $thrm)) (bc $env $k (: $prfabs (-> $prms $thrm))))
          ((: $prfarg $prms) (bc $env $k (: $prfarg $prms))))
     (: ($prfabs $prfarg) $thrm)))
;; Modal step: prove a belief (Bel c x) by entering c's context, projecting
;; all of c's beliefs into it, proving x there, then reflecting back with dox.
(= (bc $env (S $k) (: (dox $c $prf) (Bel $c $x)))
   (let* (($cbs (collapse (match &self (kbe (: $bp (Bel $c $y))) (: (proj $bp) $y))))
          ($nenv (foldr Cons $env $cbs))
          ((: $prf $x) (bc $nenv $k (: $prf $x))))
     (: (dox $c $prf) (Bel $c $x))))

;; In John's context, Mathematics is Divine (an axiom of his beliefs, depth 0).
!(assertEqual
  (bc (Cons (: (proj bjmd) (-> Mathematics Divine)) Nil) (fromNumber 0)
      (: $prf (-> Mathematics Divine)))
  (: (proj bjmd) (-> Mathematics Divine)))

;; The headline: John believes the Earth is Divine, reasoned inside his context
;; (project his beliefs, compose, reflect with dox) and exported back to the
;; universal context. (Enumerated rather than assert-equal: at this depth the
;; search may surface several equivalent compositions; the point is that a dox
;; proof of the modal goal is constructed.)
!(bc Nil (fromNumber 4) (: $prf (Bel John (-> Earth Divine))))
