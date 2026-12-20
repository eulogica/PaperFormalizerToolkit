# Induction on a least inductive set

`Toolkit.Foundations.SetTheory.InternalOmega.induction_of_leastInductive`
works with supplied membership, zero, and successor predicates. Given a
least inductive set and a represented subset cut out by a predicate,
the proof shows that this subset contains a zero and a successor of
each member. Leastness then puts every element of the original set in
the represented subset.

The Dixmier-spectra certificate instantiates the rule with the model's
membership relation, empty-set and successor predicates, and the set
given by its first-order Separation scheme. It applies throughout the
model's omega, including when its natural numbers are externally
nonstandard. The same induction constructs the finite cylinder topology.

Lean 4.33.0 with Mathlib `db584cd6d46c92f209a44c0f1c829460d327499d`
built the Toolkit module and its certificate specialization in paper
check 55. The specialization reports `propext` and `Quot.sound`.
The checked Toolkit source SHA-256 is
`698EE3E4699CC4A940DD8529B004B31AF7853EC44C79DB6C9623B11EFB1D2378`.
The check log SHA-256 is
`3AAD782970EA32DBC90D10852F0117A68F96CE21889ED9A17F083B456C00FF9C`.


Paper check 57 built the root `Toolkit` target with this import. Its
direct `#print axioms` query reports that the Toolkit theorem has
no axiom dependencies. The check log SHA-256 is
`AD67076B96BBE16F053028E4908F2C871F1D990933AF60E6946A154C0195BCBD`.


The Toolkit retrieval index contains the definition and the theorem.
Its build preserved the 322 existing declaration records and added
these two records with empty axiom lists. The installed index
SHA-256 is `09108086812F0B1BCABFE7CCAD181EA0AEBA665AC7E4955AF5ECF5C5230449E2`.


## Verified applications in the Dixmier-spectra certificate

The paper modules use this induction with the semantic ZFC carrier.
`InternalOmegaRecursionGraph` constructs the represented recursion graph
on the model's omega. `InternalNaturalAddition` derives the zero and
successor equations for addition. `InternalNaturalPairing` proves the
injectivity of the triangular pair code and constructs the represented
enumeration of pairs. `InternalFiniteNaturalFoldDecoder` proves that
two internal sequences of the same length agree if their final fold
values agree. This induction retains both entire fold graphs as
parameters and uses only the model's own natural numbers.

Paper checks 59 and 61 built those exact modules on the same Lean and
Mathlib pins. Their 19 and 16 axiom queries used only
`propext`, `Classical.choice`, and `Quot.sound`. The check log
SHA-256 values are `280630A91679F20552C1BBCE9D9AEDC4CE5A56DF5DC80F3B9C58EF517C4B5C9A`
and `847769375F81A8FC5235BDD375872084BDFFA215EEDE3484B8A6B47B090095A9`.
The application modules are under
`Papers/DixmierSpectra260926319v2/Certificate`, where their imports use
the certificate's membership language and graph representations.

## Related public Lean sources

The FormalizedFormalLogic Foundation repository at commit
`74a3056a1ec1bb40d93adc8c238aed5bfbf18895` proves represented finite
computation, with a first-order definable last value, for natural
recursion in a set-theoretic model. Its semantic ZF ordinal recursion
also derives a represented predecessor-graph equation. These are
source references for model-relative recursion in a different
formalization. The linked commit pins Lean 4.36.0. The paper modules
use Lean 4.33.0 and their own checked proofs.
[Foundation natural recursion](https://github.com/FormalizedFormalLogic/Foundation/blob/74a3056a1ec1bb40d93adc8c238aed5bfbf18895/Foundation/FirstOrder/SetTheory/NaturalNumberRec.lean#L146).
[Foundation ordinal recursion](https://github.com/FormalizedFormalLogic/Foundation/blob/74a3056a1ec1bb40d93adc8c238aed5bfbf18895/Foundation/FirstOrder/SetTheory/Recursion.lean#L393).
