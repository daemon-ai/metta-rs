;; SYNTHESIS via SUPERPOSE (clean-room rewrite, nondeterministic variant).
;;
;; Instead of a recursive chainer, candidate programs are generated directly by
;; superposing the choices and letting the type system reject the ill-typed
;; ones: function composition is enumerated by drawing each component from a
;; nondeterministic generator, and `get-type` keeps only the well-typed
;; compositions. This is the "generate-and-type-check" style of synthesis.
;;
;; ASCII encoding: composition combinator Comp. Independent reimplementation;
;; no third-party source was copied.

;; Composition combinator (reduces by applying g after f).
(: Comp (-> (-> $b $c) (-> $a $b) (-> $a $c)))
(= ((Comp $g $f) $x) ($g ($f $x)))

;; Functions to compose.
(: f (-> Number String))
(= (f $x) (if (== $x 42) "42" "Not-42"))
(: g (-> String Bool))
(= (g $x) (== $x "42"))
(: h (-> Bool Number))
(= (h True) 0)
(= (h False) 1)

;; A nondeterministic generator of the three functions.
(= (fns) f)
(= (fns) g)
(= (fns) h)

;; Enumerate a fixed set of candidate compositions.
!(superpose ((Comp f f) (Comp f g) (Comp g f) (Comp g g) (Comp h g)))

;; Generate-and-type-check: the types of all compositions of two drawn
;; functions (ill-typed draws yield error types, well-typed ones their arrow).
!(get-type (Comp (fns) (fns)))
