;; NAL (Non-Axiomatic Logic) inference, NAL-1..NAL-5, adapted for the metta-rs corpus.
;;
;; Source: the declarative content of OpenNARS-for-Applications example programs
;; (`examples/nal/{penguin,duck,similarities,symmetry,numbers}.nal` and the
;; NAL test batteries) re-expressed in the MeTTa NAL port `lib_nal.metta`
;; (hyperon-experimental). The upstream `.nal` files are in ONA's native
;; event/question syntax driven by a temporal attention engine the MeTTa library
;; does not model; the *logic* they exercise is the NAL-1..NAL-5 syllogisms and
;; structural transformations, which `lib_nal`'s single-step `|-` operator
;; applies directly. Each `!`-bang is one inference step over ground judgements.
;;
;; `|-` returns the deduplicated set of all conclusions derivable from the
;; premises under every NAL rule, each paired with its computed truth value.
;; Inheritance `-->`, similarity `<->`, implication `==>`; truth `(stv f c)`.

!(import! &self nal_stdlib)
!(import! &self lib_nal)

;; ===========================================================================
;; NAL-1: inheritance syllogisms (penguin.nal)
;; ===========================================================================

;; Revision: two independent truths for the SAME statement <bird --> flyer>.
!(|- ((--> bird flyer) (stv 1.0 0.9))
     ((--> bird flyer) (stv 0.0 0.9)))

;; Deduction + Exemplification: <raven --> bird>, <bird --> animal>
;;   |- <raven --> animal> (deduction) and <animal --> raven> (exemplification).
!(|- ((--> raven bird) (stv 1.0 0.9))
     ((--> bird animal) (stv 1.0 0.9)))

;; Induction: shared subject <swan --> bird>, <swan --> swimmer>
;;   |- <swimmer --> bird>.
!(|- ((--> swan bird) (stv 1.0 0.9))
     ((--> swan swimmer) (stv 0.8 0.9)))

;; Abduction: shared predicate <raven --> bird>, <penguin --> bird>
;;   |- <penguin --> raven>.
!(|- ((--> raven bird) (stv 1.0 0.9))
     ((--> penguin bird) (stv 0.9 0.9)))

;; ===========================================================================
;; NAL-2: similarity (duck.nal / similarities.nal / symmetry.nal)
;; ===========================================================================

;; Structural intersection / symmetry: <duck <-> swan>  |-  <swan <-> duck>.
!(|- ((<-> duck swan) (stv 0.9 0.9)))

;; Comparison: shared predicate <t1 --> quacks>, <t2 --> quacks>
;;   |- <t2 <-> t1>.
!(|- ((--> t1 quacks) (stv 1.0 0.9))
     ((--> t2 quacks) (stv 0.9 0.9)))

;; Resemblance: <robin <-> bird>, <bird <-> animal>  |-  <robin <-> animal>.
!(|- ((<-> bird animal) (stv 0.8 0.9))
     ((<-> robin bird) (stv 0.9 0.9)))

;; Analogy: <crow --> bird>, <crow <-> raven>  |-  links via similarity.
!(|- ((--> crow bird) (stv 1.0 0.9))
     ((<-> crow raven) (stv 0.9 0.9)))

;; Property / instance: <tweety --> (ExtSet bird)>  |-  similarity restatement.
!(|- ((--> tweety (ExtSet bird)) (stv 1.0 0.9)))

;; ===========================================================================
;; NAL-3: set and intersection decomposition
;; ===========================================================================

;; Extensional set decomposition: <({} Tom Jerry) --> mammal>
;;   |- <({} Tom) --> mammal> and <({} Jerry) --> mammal>.
!(|- ((--> ({} Tom Jerry) mammal) (stv 1.0 0.9)))

;; Intensional set decomposition: <pixel --> ([] red green)>
;;   |- <pixel --> ([] red)> and <pixel --> ([] green)>.
!(|- ((--> pixel ([] red green)) (stv 1.0 0.9)))

;; Extensional intersection decomposition: <(∪ cat dog) --> pet>  |-  components.
!(|- ((--> (∪ cat dog) pet) (stv 1.0 0.9)))

;; Intensional intersection decomposition: <animal --> (∩ furry warm)>.
!(|- ((--> animal (∩ furry warm)) (stv 1.0 0.9)))

;; ===========================================================================
;; NAL-4: relational reasoning over products (×)
;; ===========================================================================

;; Abduction over relation components:
;;   <(× acid base) --> reacts>, <(× salt base) --> reacts>  |-  <salt --> acid>.
!(|- ((--> (× acid base) reacts) (stv 1.0 0.9))
     ((--> (× salt base) reacts) (stv 0.9 0.9)))

;; Deduction into a relation component:
;;   <(× acid base) --> reacts>, <strong --> acid>  |-  <(× strong base) --> reacts>.
!(|- ((--> (× acid base) reacts) (stv 1.0 0.9))
     ((--> strong acid) (stv 0.8 0.9)))

;; ===========================================================================
;; NAL-5: higher-order implication, negation, conjunction (numbers.nal)
;; ===========================================================================

;; Implication syllogism: <rain ==> wet>, <wet ==> slippery>  |-  <rain ==> slippery>.
!(|- ((==> rain wet) (stv 1.0 0.9))
     ((==> wet slippery) (stv 0.9 0.9)))

;; Higher-order deduction (detachment): rain, <rain ==> wet>  |-  wet.
!(|- (rain (stv 1.0 0.9))
     ((==> rain wet) (stv 0.9 0.9)))

;; Higher-order abduction: wet, <rain ==> wet>  |-  rain.
!(|- (wet (stv 1.0 0.9))
     ((==> rain wet) (stv 0.9 0.9)))

;; Negation elimination: <(¬ sunny) {1.0 0.9}>  |-  <sunny {0.0 0.9}>.
!(|- ((¬ sunny) (stv 1.0 0.9)))

;; Conjunction decomposition: <(∧ cold windy) {1.0 0.9}>  |-  cold and windy.
!(|- ((∧ cold windy) (stv 1.0 0.9)))
