;; NAL-7 (temporal / event) inference, adapted for the metta-rs corpus.
;;
;; Source: the temporal content of OpenNARS-for-Applications example programs
;; (`examples/nal/{numbers,symmetry,similarities,door}.nal`), where events occur
;; in time (`:|:`) and the reasoner forms predictive implications. The MeTTa NAL
;; port models the *logic* of these temporal relations with the `|-t` operator
;; over the NAL-7 rule set in `lib_nal.metta`:
;;   =/> predictive implication, =|> concurrent implication,
;;   </> predictive equivalence, <|> concurrent equivalence, &/ sequence.
;; Each `!`-bang is one temporal inference step over ground event judgements.
;;
;; `|-t` returns the deduplicated set of all conclusions derivable from the
;; premises under every NAL-7 rule, each with its computed truth `(stv f c)`.

!(import! &self nal_stdlib)
!(import! &self lib_nal)

;; ===========================================================================
;; Temporal induction + sequencing: two co-occurring events
;;   |- predictive implication <press =/> open> and sequence <press &/ open>.
;; (door.nal: pressing the handle precedes the door opening.)
;; ===========================================================================
!(|-t (press (stv 1.0 0.9))
      (open (stv 1.0 0.9)))

;; ===========================================================================
;; Predictive-implication syllogism (=/>):
;;   <press =/> open>, <open =/> enter>  |-  <press =/> enter>.
;; ===========================================================================
!(|-t ((=/> press open) (stv 1.0 0.9))
      ((=/> open enter) (stv 0.9 0.9)))

;; ===========================================================================
;; Concurrent-implication syllogism (=|>):
;;   <hot =|> expand>, <expand =|> crack>  |-  <hot =|> crack>.
;; ===========================================================================
!(|-t ((=|> hot expand) (stv 1.0 0.9))
      ((=|> expand crack) (stv 0.8 0.9)))

;; ===========================================================================
;; Predictive equivalence (</>) resemblance:
;;   <a </> b>, <b </> c>  |-  <a </> c>.
;; ===========================================================================
!(|-t ((</> a b) (stv 1.0 0.9))
      ((</> b c) (stv 0.9 0.9)))

;; ===========================================================================
;; Analogy bridging equivalence and implication:
;;   <a </> b>, <b =/> g>  |-  <a =/> g>.
;; (similarities.nal: a quacking event is equivalent to picking, predicting G.)
;; ===========================================================================
!(|-t ((</> a b) (stv 1.0 0.9))
      ((=/> b g) (stv 0.9 0.9)))

;; ===========================================================================
;; Temporal conditional detachment:
;;   press, <press =/> open>  |-  open.
;; ===========================================================================
!(|-t (press (stv 1.0 0.9))
      ((=/> press open) (stv 0.9 0.9)))

;; ===========================================================================
;; Concurrent-equivalence introduction:
;;   <a =|> b>, <b =|> a>  |-  <a <|> b>.
;; ===========================================================================
!(|-t ((=|> a b) (stv 1.0 0.9))
      ((=|> b a) (stv 0.9 0.9)))
