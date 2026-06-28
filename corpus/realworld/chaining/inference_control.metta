;; INFERENCE CONTROL over a curried backward chainer (clean-room rewrite).
;;
;; The controlled chainer `cbc` takes, in addition to the query and a context,
;; two context updaters and a termination predicate that wrap every
;; nondeterministic branch (base case, recursive step, match). With a depth
;; context it reproduces an ordinary depth-bounded chainer; with a richer
;; context (depth + target theorem) it *prunes* useless rules -- the essence of
;; inference control -- finding the same proof while exploring far less.
;;
;; ASCII encoding: object implication is (Imp a b); composition combinator Comp.
;; Independent reimplementation; no third-party source was copied.

(: Nat Type)
(: Z Nat)
(: S (-> Nat Nat))
(: fromNumber (-> Number Nat))
(= (fromNumber $n) (if (<= $n 0) Z (S (fromNumber (- $n 1)))))
(: dec (-> Nat Nat))
(= (dec Z) Z)
(= (dec (S $k)) $k)
(: is-zero (-> Nat Bool))
(= (is-zero Z) True)
(= (is-zero (S $k)) False)

;; True iff $lhs unifies with $rhs.
(: unifies (-> $a $a Bool))
(= (unifies $lhs $rhs) (case $rhs (($lhs True) ($_ False))))

;; Knowledge + rule base, stored as (kbe (: NAME TYPE)) facts in &self.
(kbe (: ab (Imp A B)))
(kbe (: bc (Imp B C)))
(kbe (: a A))
(kbe (: ModusPonens (-> (Imp $p $q) (-> $p $q))))
(kbe (: Deduction (-> (Imp $q $r) (-> (Imp $p $q) (Imp $p $r)))))
(kbe (: Comp (-> (-> $q $r) (-> (-> $p $q) (-> $p $r)))))

;; Controlled backward chainer.
(: cbc (-> (-> $a $ct $ct) (-> $a $ct $ct) (-> $a $ct Bool) $ct $a $a))
;; Base case: terminate (prune) or query the kb (then a match-time guard).
(= (cbc $absupd $argupd $tmn $ctx (: $prf $ccln))
   (if ($tmn (: $prf $ccln) $ctx)
       (empty)
       (match &self (kbe (: $prf $ccln))
              (if ($tmn (: $prf $ccln) $ctx) (empty) (: $prf $ccln)))))
;; Recursive step: recurse only if not pruned.
(= (cbc $absupd $argupd $tmn $ctx (: ($prfabs $prfarg) $ccln))
   (if ($tmn (: ($prfabs $prfarg) $ccln) $ctx)
       (empty)
       (let* (((: $prfabs (-> $prms $ccln))
               (cbc $absupd $argupd $tmn ($absupd (: ($prfabs $prfarg) $ccln) $ctx)
                    (: $prfabs (-> $prms $ccln))))
              ((: $prfarg $prms)
               (cbc $absupd $argupd $tmn ($argupd (: ($prfabs $prfarg) $ccln) $ctx)
                    (: $prfarg $prms))))
         (: ($prfabs $prfarg) $ccln))))

;;;;;;;;;;;;;;;;;;;;;;
;; Context is depth ;;
;;;;;;;;;;;;;;;;;;;;;;
(: depth-updater (-> $a Nat Nat))
(= (depth-updater $query $depth) (dec $depth))
(: depth-terminator (-> $a Nat Bool))
(= (depth-terminator $query $depth) (is-zero $depth))

;; Depth 0 prunes everything.
!(assertEqualToResult
  (cbc depth-updater depth-updater depth-terminator (fromNumber 0) (: $prf A))
  ())
;; Plain depth control reproduces the ordinary chainer.
!(assertEqual
  (cbc depth-updater depth-updater depth-terminator (fromNumber 2) (: $prf A))
  (: a A))
!(assertEqual
  (cbc depth-updater depth-updater depth-terminator (fromNumber 3) (: $prf B))
  (: ((ModusPonens ab) a) B))
!(assertEqual
  (cbc depth-updater depth-updater depth-terminator (fromNumber 4) (: $prf C))
  (: ((ModusPonens bc) ((ModusPonens ab) a)) C))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;; Context is depth and target theorem ;;
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;; Observations: for an (Imp x y) goal modus ponens is useless; otherwise
;; deduction is useless; composition is always useless. The control theory
;; prunes the useless rule so only the single intended proof survives.
(: TD Type)
(: MkTD (-> $a Nat TD))
(: td-updater (-> $a TD TD))
(= (td-updater $query (MkTD $trg $depth)) (MkTD $trg (dec $depth)))
(: td-terminator (-> $a TD Bool))
(= (td-terminator (: $prf $thm) (MkTD $trg $depth))
   (or (is-zero $depth)
       (or (== $prf Comp)
           (if (unifies $trg (Imp $x $y))
               (== $prf ModusPonens)
               (== $prf Deduction)))))

;; Guided: C at depth 5 yields exactly one proof (deduction pruned).
!(assertEqual
  (cbc td-updater td-updater td-terminator (MkTD C (fromNumber 5)) (: $prf C))
  (: ((ModusPonens bc) ((ModusPonens ab) a)) C))
;; Guided: (Imp A C) is found via deduction (modus ponens pruned).
!(assertEqual
  (cbc td-updater td-updater td-terminator (MkTD (Imp A C) (fromNumber 4)) (: $prf (Imp A C)))
  (: ((Deduction bc) ab) (Imp A C)))
;; Guided: (-> A C) has no proof under the control theory (all routes pruned).
!(assertEqualToResult
  (cbc td-updater td-updater td-terminator (MkTD (-> A C) (fromNumber 4)) (: $prf (-> A C)))
  ())
