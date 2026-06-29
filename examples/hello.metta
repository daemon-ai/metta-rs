;; A tiny MeTTa program for the `metta` CLI.
;;   metta examples/hello.metta
;;   metta --reference examples/hello.metta   ; same results via the oracle

;; Grounded arithmetic.
!(+ 2 3)

;; Deterministic recursion (the native tier turns this O(depth^2) -> O(depth)).
(= (count $n) (if (== $n 0) done (count (- $n 1))))
!(count 5)

;; A small knowledge base + a query.
(parent tom bob)
(parent bob ann)
!(match &self (parent $x ann) $x)
