# Dense translations on compact metrizable groups

`Toolkit.Foundations.Topology.CompactDenseTranslation` constructs the left action of a group
through a homomorphism into a compact metrizable group and normalizes Haar measure on the whole
group. An injective homomorphism gives freeness. A dense image gives minimality and ergodicity.
When the compact group is infinite, its Haar probability has null singletons. The package theorem
is `Toolkit.Foundations.Topology.compactDenseTranslation_facts`.

Kechris and Miller use a countable dense subgroup of an infinite compact metrizable group in
Example 3.2. Their argument establishes that left translations preserve Haar probability and act
ergodically. The Lean result accepts a homomorphism and places no countability condition on its
domain. The book is a source for the example and the manuscript citation. The Lean proof uses
Mathlib and introduces no literature axiom. [Alexander S. Kechris and Benjamin D. Miller,
*Topics in Orbit Equivalence* (2004), Example 3.2, pp. 4–5](https://link.springer.com/book/10.1007/b99421).

The ergodicity proof uses the regular action instance from `Mathlib.Dynamics.Ergodic.Action.Regular`
and `ErgodicSMul.trans_isMinimal` from `Mathlib.Dynamics.Ergodic.Action.OfMinimal`. The
implementation uses Lean `v4.33.0` and Mathlib revision
`db584cd6d46c92f209a44c0f1c829460d327499d`.
[Pinned regular action](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Dynamics/Ergodic/Action/Regular.lean).
[Pinned transfer from minimality](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Dynamics/Ergodic/Action/OfMinimal.lean).

The Dixmier certificate applies this result to its dyadic completion of
`Matrix.SpecialLinearGroup (Fin 3) ℤ`. The certificate supplies the arithmetic completion and
its Property(T) input.
