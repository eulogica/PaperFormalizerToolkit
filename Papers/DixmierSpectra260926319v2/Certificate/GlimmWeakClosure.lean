module

public import Mathlib.Analysis.InnerProductSpace.WeakOperatorTopology
public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.UnitaryEquivalence

/-!
# Glimm's weak-closure definition of type I

The predicate uses the weak operator topology and the discrete projection
condition for each represented von Neumann algebra. The discrete projection
condition is expressed inside the operator image closure, so the unit of
a degenerate representation need not be the identity of the ambient space.
Passing to the essential subspace preserves the represented weak closure
and its corners. See Blackadar, Operator Algebras, III.1.4.4–III.1.4.7.

Glimm (1961), Theorem 1(a2), (a5), printed p. 582, DOI 10.2307/1970319,
states that a separable algebra satisfies this predicate if and only if each
irreducible image contains all compact operators. The predicate is recorded
here for comparison only: the certificate uses the second condition, which is
`IsTypeI`, and Theorem 1 is neither proved nor assumed.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Toolkit.Tricks.Analysis.Normed

universe u

/-- The represented image closed in the weak operator topology. -/
def representationWeakClosure {A : Type u} [NonUnitalCStarAlgebra A]
    (π : HilbertRepresentation A) : Set (π.H →L[ℂ] π.H) :=
  ContinuousLinearMapWOT.ofCLM ⁻¹'
    closure (Set.range fun a : A => (ContinuousLinearMapWOT.ofCLM (π.hom a) :
      π.H →WOT[ℂ] π.H))

/-- Every nonzero projection in each weak closure has a nonzero abelian
subprojection. The abelian condition is commutativity of the compressed corner. -/
def HasTypeIWeakClosures (A : Type u) [NonUnitalCStarAlgebra A] : Prop :=
  ∀ π : HilbertRepresentation A,
    let W := representationWeakClosure π
    ∀ p ∈ W, p ≠ 0 → IsSelfAdjoint p → p * p = p →
      ∃ e ∈ W, e ≠ 0 ∧ IsSelfAdjoint e ∧ e * e = e ∧ p * e = e ∧
        ∀ x ∈ W, ∀ y ∈ W, Commute (e * x * e) (e * y * e)

end Papers.DixmierSpectra260926319v2.Certificate
