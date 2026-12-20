module
public import Papers.PedersenFellMooreRanks.Helpers.DualTopology
public import Papers.PedersenFellMooreRanks.Helpers.FiniteWeights
public import Papers.PedersenFellMooreRanks.Helpers.UpperMultiplicity
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-!
# Dimension and positive-element weights
-/

@[expose] public section

universe u

namespace Papers.PedersenFellMooreRanks


open Ordinal Set
-- @env: S2
variable (A : Type u) [NonUnitalCStarAlgebra A] -- @realizes A(complex nonunital C-star algebra)

/-- For [a complex C-star algebra](hyp:A), its [unitary dual](goal) is the space of
irreducible Hilbert-space representations identified up to unitary equivalence. -/
abbrev AlgebraUnitaryDual := AlgebraDual.{u, u} A
  -- @realizes \widehat{A}(irreducibles modulo unitary equivalence)

/-- For [a complex C-star algebra](hyp:A) and [a point of its unitary dual](hyp:t),
the [selected representation](goal) is a chosen irreducible representative of that point. -/
noncomputable def selectedAlgebraRepresentation (t : AlgebraDual.{u, u} A) :=
  Quotient.out t -- @realizes \pi(chosen irreducible Hilbert representation)

/-- For [a complex C-star algebra](hyp:A) and [an irreducible representation of it](hyp:π),
the [representation Hilbert space](goal) is the Hilbert space on which it acts. -/
abbrev representationHilbertSpace (π : IrreducibleHilbertRepresentation.{u, u} A) :=
  π.1.H -- @realizes \Hspace_\pi(complex Hilbert carrier)

/-- For [a complex C-star algebra](hyp:A) and [an irreducible representation of it](hyp:π),
the [representation class](goal) is its unitary-equivalence class in the unitary dual. -/
def algebraRepresentationClass (π : IrreducibleHilbertRepresentation.{u, u} A) :
    AlgebraDual.{u, u} A := Quotient.mk _ π -- @realizes [\pi](unitary equivalence class)

/-- For [a complex C-star algebra](hyp:A), [an element](hyp:a) is [positive](goal) if it
can be written as the adjoint of some element multiplied by that element. -/
def IsPositive (a : A) : Prop := ∃ b : A, a = star b * b -- @realizes a(positive element)

/-- [A complex C-star algebra](hyp:A) is [Type I](goal) if the image of every irreducible
Hilbert-space representation contains every compact operator on its representation space. -/
def IsTypeIAlgebra : Prop := ∀ π : IrreducibleHilbertRepresentation.{u, u} A,
  ∀ T : π.1.H →L[ℂ] π.1.H, IsCompactOperator T → ∃ a : A, π.1.ρ a = T

/-- [A complex C-star algebra](hyp:A) is [preliminary](goal) if every irreducible
Hilbert-space representation of it is finite-dimensional. -/
def IsPreliminaryAlgebra : Prop :=
  ∀ π : IrreducibleHilbertRepresentation.{u, u} A, FiniteDimensional ℂ π.1.H

/-- Blackadar, *Operator Algebras* (2006), IV.1.3.3(ii), DOI 10.1007/3-540-28517-2, states
that if every irreducible representation of a C*-algebra is finite-dimensional, then the algebra
is liminal. In this formalization that means each irreducible image contains every compact
operator, as encoded by IsTypeIAlgebra. The pinned repository and bounded public search contain no
Lean formalization of this cited representation-classification result; see
lean-audit-blackadar-finite-irrep-liminal-2026-11-10 in the source-axiom ledger. -/
-- @source-axiom: helper:blackadar-finite-irreducibles-liminal
axiom blackadar_finiteIrreducibles_are_liminal {A : Type u} [NonUnitalCStarAlgebra A]
    (hA : IsPreliminaryAlgebra A) : IsTypeIAlgebra A

/-- For [a complex C-star algebra](hyp:A), the [separable Type I property](goal) means
that [the algebra is separable](step:1) and [it is Type I](step:2). -/
def IsSeparableTypeIAlgebra : Prop := TopologicalSpace.SeparableSpace A ∧ IsTypeIAlgebra A

namespace Assumptions
-- @node: helper:legacy-pin-26
/-- For [a complex C-star algebra](hyp:A), the [legacy weight-context assumption](goal)
requires the algebra to be separable and Type I. -/
def pin_26 : Prop := IsSeparableTypeIAlgebra A -- @realizes A(separable Type I weight context)
end Assumptions

/-- For [a complex C-star algebra](hyp:A) and [a point of its unitary dual](hyp:t),
the [algebra dimension at that point](goal) is the dimension of a chosen representative's
Hilbert space, recorded as infinity when it is not finite-dimensional. -/
noncomputable def algebraDimension (t : AlgebraDual.{u, u} A) : ℕ∞ :=
  HilbertRepresentation.hilbertDimension (Quotient.out t).1.H

/-- For [a complex C-star algebra](hyp:A) and [a point of its unitary dual](hyp:t),
the [natural-number algebra dimension](goal) is the representation dimension when finite,
and zero when the dimension is infinite. -/
noncomputable def naturalAlgebraDimension (t : AlgebraDual.{u, u} A) : ℕ :=
  (algebraDimension A t).toNat

-- @node: def:definition-5
/-- For [a complex C-star algebra](hyp:A) that [is separable and has only finite-dimensional
irreducible representations](hyp:_hA), its [Pedersen weight](goal) at [a point of the unitary
dual](hyp:t) is the natural-number dimension of that representation class. -/
noncomputable def pedersenWeight
    (_hA : TopologicalSpace.SeparableSpace A ∧ IsPreliminaryAlgebra A)
    (t : AlgebraDual.{u, u} A) : ℕ :=
  naturalAlgebraDimension A t -- @realizes w_A(dimension on a separable preliminary algebra)

-- @node: def:definition-6
/-- For [a complex C-star algebra](hyp:A) that [is separable and has only finite-dimensional
irreducible representations](hyp:hA), the [Pedersen rank data](goal) are the order-rank data
associated with its dimension weight on the unitary dual. -/
noncomputable def algebraPedersenData
    (hA : TopologicalSpace.SeparableSpace A ∧ IsPreliminaryAlgebra A) :=
  orderRankData (pedersenWeight A hA)

/-- For [a complex C-star algebra](hyp:A) and [an element](hyp:a) that [is positive](hyp:_ha),
the [positive-element rank](goal) at [a point of the unitary dual](hyp:t) is the dimension of
the closure of the element's operator range in a chosen representative, allowing infinity. -/
noncomputable def positiveElementRank (a : A) (_ha : IsPositive A a)
    (t : AlgebraDual.{u, u} A) : ℕ∞ :=
  (Quotient.out t).1.closedRangeDimension a

-- @node: def:wa
/-- For [a complex C-star algebra](hyp:A) that [is separable and Type I](hyp:_hA), and
[an element](hyp:a) that [is positive](hyp:ha), the [positive-element weight](goal) at
[a point of the unitary dual](hyp:t) is the dimension of its closed operator range,
allowing infinity. -/
noncomputable def positiveElementWeight (_hA : Assumptions.pin_26 A)
    (a : A) (ha : IsPositive A a) (t : AlgebraDual.{u, u} A) : ℕ∞ :=
  positiveElementRank A a ha t -- @realizes w_a(closed operator-range dimension)

namespace Assumptions
-- @node: ass:f-le-p-algebra
/-- For [a complex C-star algebra](hyp:A), the [algebraic assumption for the rank
comparison](goal) requires [separability](step:1) and [finite-dimensionality of every
irreducible representation](step:2). -/
def f_le_p_algebra : Prop := TopologicalSpace.SeparableSpace A ∧ IsPreliminaryAlgebra A
-- @node: helper:legacy-homogeneous-dimension-reading
/-- For [a family of complex C-star algebras](hyp:D), the [homogeneous-dimension
assumption](goal) requires each algebra to have a single dimension, possibly infinite,
shared by all of its irreducible representation classes. -/
def pin_14 {ι : Type*} (D : ι → Type u) [∀ i, NonUnitalCStarAlgebra (D i)] : Prop :=
  ∀ i, ∃ d : ℕ∞, ∀ t : AlgebraDual.{u, u} (D i), algebraDimension (D i) t = d

-- @node: helper:legacy-pin-30-homogeneous-family
/-- For [a family of complex C-star algebras](hyp:D), the [legacy homogeneous-family
assumption](goal) requires the dimension of irreducible representations to be constant
within each algebra in the family. -/
def pin_30 {ι : Type*} (D : ι → Type u) [∀ i, NonUnitalCStarAlgebra (D i)] : Prop :=
  pin_14 D
end Assumptions

-- @node: hilbertDimension_eq_of_linearEquiv
/-- Given [a complex-linear equivalence between two inner-product spaces](hyp:e),
[their dimensions agree, with every infinite dimension recorded as infinity](goal). -/
lemma hilbertDimension_eq_of_linearEquiv {H K : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (e : H ≃ₗ[ℂ] K) :
    HilbertRepresentation.hilbertDimension H = HilbertRepresentation.hilbertDimension K := by
  classical
  have hfinite : FiniteDimensional ℂ H ↔ FiniteDimensional ℂ K :=
    ⟨fun _ ↦ e.finiteDimensional, fun _ ↦ e.symm.finiteDimensional⟩
  unfold HilbertRepresentation.hilbertDimension
  rw [hfinite, e.finrank_eq]

-- @node: closedRangeDimension_eq_of_unitaryEquivalent
/-- If [two representations are unitarily equivalent](hyp:h), then for any algebra element
[the closures of its operator ranges in those representations have equal dimension](goal). -/
lemma closedRangeDimension_eq_of_unitaryEquivalent
    {π σ : HilbertRepresentation.{u, u} A} (h : π.UnitaryEquivalent σ) (a : A) :
    π.closedRangeDimension a = σ.closedRangeDimension a := by
  obtain ⟨U, hU⟩ := h
  let P := LinearMap.range (π.ρ a).toLinearMap
  let Q := LinearMap.range (σ.ρ a).toLinearMap
  have hrange : P.map U.toLinearEquiv.toLinearMap = Q := by
    ext y
    constructor
    · rintro ⟨x, ⟨z, rfl⟩, rfl⟩
      exact ⟨U z, (hU a z).symm⟩
    · rintro ⟨z, rfl⟩
      refine ⟨π.ρ a (U.symm z), ⟨U.symm z, rfl⟩, ?_⟩
      simpa using hU a (U.symm z)
  have hclosure : P.topologicalClosure.map U.toLinearEquiv.toLinearMap =
      Q.topologicalClosure := by
    apply SetLike.coe_injective
    simp only [Submodule.map_coe, Submodule.topologicalClosure_coe]
    change U.toHomeomorph '' closure (P : Set π.H) = closure (Q : Set σ.H)
    rw [U.toHomeomorph.image_closure]
    exact congrArg closure (congrArg (fun S : Submodule ℂ σ.H ↦ (S : Set σ.H)) hrange)
  exact hilbertDimension_eq_of_linearEquiv
    (U.toLinearEquiv.ofSubmodules P.topologicalClosure Q.topologicalClosure hclosure)

-- @node: algebraDimension_eq
/-- For any irreducible representation, [the algebra dimension of its unitary-equivalence
class equals the dimension of its Hilbert space, allowing infinity](goal). -/
lemma algebraDimension_eq (π : IrreducibleHilbertRepresentation.{u, u} A) :
    algebraDimension A (Quotient.mk _ π) = HilbertRepresentation.hilbertDimension π.1.H := by
  have h : (Quotient.out (Quotient.mk (irreducibleRepresentationSetoid A) π)).1.UnitaryEquivalent
      π.1 := @Quotient.exact _ (irreducibleRepresentationSetoid A) _ _
        (Quotient.out_eq (Quotient.mk _ π))
  obtain ⟨U, _⟩ := h
  exact hilbertDimension_eq_of_linearEquiv U.toLinearEquiv

-- @node: positiveElementRank_eq
/-- If [an algebra element is positive](hyp:ha), then in any irreducible representation
[its rank at that representation's equivalence class equals the dimension of its closed
operator range in the representation](goal). -/
lemma positiveElementRank_eq (a : A) (ha : IsPositive A a)
    (π : IrreducibleHilbertRepresentation.{u, u} A) :
    positiveElementRank A a ha (Quotient.mk _ π) = π.1.closedRangeDimension a := by
  exact closedRangeDimension_eq_of_unitaryEquivalent A
    (@Quotient.exact _ (irreducibleRepresentationSetoid A) _ _
      (Quotient.out_eq (Quotient.mk _ π))) a

-- @node: positiveElementWeight_eq
/-- If [the algebra is separable and Type I](hyp:hA) and [an element is positive](hyp:ha),
then in any irreducible representation [the element's weight at that representation's
equivalence class equals the dimension of its closed operator range](goal). -/
lemma positiveElementWeight_eq (hA : Assumptions.pin_26 A)
    (a : A) (ha : IsPositive A a) (π :
  IrreducibleHilbertRepresentation.{u, u} A) :
    positiveElementWeight A hA a ha (Quotient.mk _ π) = π.1.closedRangeDimension a := by
  exact positiveElementRank_eq A a ha π

/-- Archbold and Somerset, “Transition probabilities and trace functions for C*-algebras,”
Mathematica Scandinavica 73 (1993), Theorem 2.4 and Corollary 2.5, DOI 10.7146/math.scand.a-12458.
The draft's derivation at processed.tex:319 applies the dimension estimate to the unitary dual;
this is precisely the sequence-limit weight inequality for the finite-dimensional representation
dimension. No corresponding Lean formalization was found in the pinned repository or bounded public
search; see lean-audit-archbold-somerset-weight-2026-11-10 in the source-axiom ledger. -/
axiom naturalAlgebraDimension_weight_inequality (hA : IsPreliminaryAlgebra A) :
    Assumptions.weight_inequality (AlgebraDual A)
      (fun t ↦ (naturalAlgebraDimension A t : ℕ∞))

/-- R. J. Archbold and D. W. B. Somerset, “Transition probabilities and trace functions for
C*-algebras,” Mathematica Scandinavica 73 (1993), Theorem 2.4 and Corollary 2.5,
DOI 10.7146/math.scand.a-12458. The paper’s derivation at processed.tex:338–344 applies
Theorem 2.4 to the positive functional-calculus cutoffs of a and passes to the support
projection; this is the cited rank-weight inequality for positive elements. No corresponding
Lean development was found in the pinned repository or bounded public code search; see
lean-audit-archbold-somerset-weight-2026-11-10 in the run source-axiom ledger. -/
axiom positiveElementWeight_weight_inequality (hA : Assumptions.pin_26 A)
    (a : A) (ha : IsPositive A a) :
    Assumptions.weight_inequality (AlgebraDual.{u, u} A)
      (positiveElementWeight A hA a ha)



end Papers.PedersenFellMooreRanks
