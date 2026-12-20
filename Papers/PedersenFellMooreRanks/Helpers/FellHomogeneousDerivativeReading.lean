module

public import Papers.PedersenFellMooreRanks.Helpers.SectionEstimate

/-! # Fell's local matrix form in the derivative quotient used by the paper -/

@[expose] public section

universe u

namespace Papers.PedersenFellMooreRanks

open scoped ZeroAtInfty ComplexOrder

-- @node: lem:fell-homogeneous-local-form
/-- [Fell's local matrix-form assertion for a positive section's derivative quotient](goal)
says that, under the compatible identifications of the section dual and quotient dual, every
open neighborhood of the transported section point on which the dimension equals the section
weight contains a smaller open neighborhood whose associated ideal is isomorphic to the
continuous matrix-valued functions vanishing at infinity, with that matrix size. -/
def fellDerivativeHomogeneousLocalFormStatement : Sort 0 :=
  ∀ (A : Type u) [NonUnitalCStarAlgebra A] (hA : IsSeparableTypeIAlgebra A)
    (t : AlgebraDual.{u, u} A) (s : PositiveLocalSection A t)
    (eB : AlgebraDual.{u, u} (localSectionSubalgebra A s) ≃ₜ s.U),
    (∀ r, algebraDimension (localSectionSubalgebra A s) r =
      positiveElementWeight A hA s.element s.data.1.2.2 (eB r).1) →
    (∀ r, HereditaryRestrictionCorresponds A (localSectionSubalgebra A s)
      (Quotient.out (eB r).1).1 (Quotient.out r).1) →
    ∀ (J : ClosedStarIdeal (localSectionSubalgebra A s))
      (e : AlgebraDual.{u, u} (ClosedStarIdeal.CStarQuotient J) ≃ₜ
        {x : s.U // x ∈ weightDerivative s.weight (pointOrder s.weight ⟨t, s.data.2.2.1⟩)}),
    (∀ r, r ∈ quotientDualClosedHull J ↔
      eB r ∈ weightDerivative s.weight (pointOrder s.weight ⟨t, s.data.2.2.1⟩)) →
    (∀ r, (e r).1 = eB (quotientDualPullback J r)) →
    IsSectionQuotientIdentification A s J e →
    ∀ ht : (⟨t, s.data.2.2.1⟩ : s.U) ∈
      weightDerivative s.weight (pointOrder s.weight ⟨t, s.data.2.2.1⟩),
    let q := e.symm ⟨⟨t, s.data.2.2.1⟩, ht⟩
    let n := s.weight ⟨t, s.data.2.2.1⟩
    ∀ W : Set (AlgebraDual.{u, u} (ClosedStarIdeal.CStarQuotient J)),
      IsOpen W → q ∈ W →
      (∀ r ∈ W, algebraDimension (ClosedStarIdeal.CStarQuotient J) r = (n : ℕ∞)) →
      ∃ (V : Set (AlgebraDual.{u, u} (ClosedStarIdeal.CStarQuotient J)))
        (K : ClosedStarIdeal (ClosedStarIdeal.CStarQuotient J)),
        IsOpen V ∧ q ∈ V ∧ V ⊆ W ∧
        V = {r | ¬ (K.ideal : Set _) ⊆ algebraKernel r} ∧
        Nonempty (idealAsSubalgebra K ≃⋆ₐ[ℂ] C₀(V, CStarMatrix (Fin n) (Fin n) ℂ))

-- @node: helper:fell-derivative-size-positive-finite
/-- [The section weight at its base point is positive and, viewed as an extended natural
number, equals the weight of the section's positive element there](goal). -/
theorem fellDerivativeSize_positive_finite
    (A : Type u) [NonUnitalCStarAlgebra A] (t : AlgebraDual.{u, u} A)
    (s : PositiveLocalSection A t) :
    0 < s.weight ⟨t, s.data.2.2.1⟩ ∧
      ((s.weight ⟨t, s.data.2.2.1⟩ : ℕ) : ℕ∞) =
        positiveElementWeight A s.algebra_domain s.element s.data.1.2.2 t := by
  constructor
  · exact ENat.toNat_pos
      (ne_of_gt (s.data.2.2.2.1 t s.data.2.2.1).1)
      (ne_of_lt (s.data.2.2.2.1 t s.data.2.2.1).2)
  · exact ENat.natCast_toNat (ne_of_lt (s.data.2.2.2.1 t s.data.2.2.1).2)

-- @node: helper:fell-derivative-local-form-proof
-- @quoted-node: lem:fell-homogeneous-local-form
/-- [Fell's local matrix-form assertion holds for the derivative quotient of a positive local
section, with matrix size equal to the section weight at its base point](goal). -/
theorem fellDerivativeHomogeneousLocalForm : fellDerivativeHomogeneousLocalFormStatement.{u} := by
  intro A _ hA t s _eB _hBdim _hBrel J e _hHull _hDiagram _hIdent ht
  dsimp only
  intro W hW hqW hHomogeneous
  exact fellHomogeneousLocalFormStatement A hA t s J _
    (fellDerivativeSize_positive_finite A t s).1 _ W hW hqW hHomogeneous

-- @node: helper:fell-derivative-full-context-exists
-- keep: This theorem certifies that every contextual hypothesis in the quoted Fell application is constructed from the original section; it is retained as whole-paper correspondence evidence and adds no hypothesis to the rank estimate.
/-- If [the algebra is separable and of type I](hyp:hA), [there are compatible
identifications of the section dual and its derivative quotient dual, respecting dimensions
and hereditary restriction, and an open neighborhood of the transported base point on which
the quotient dimension equals the section weight at that point](goal). -/
theorem fellDerivativeFullContext_exists
    (A : Type u) [NonUnitalCStarAlgebra A] (hA : IsSeparableTypeIAlgebra A)
    (t : AlgebraDual.{u, u} A) (s : PositiveLocalSection A t) :
    ∃ (eB : AlgebraDual.{u, u} (localSectionSubalgebra A s) ≃ₜ s.U),
      (∀ r, algebraDimension (localSectionSubalgebra A s) r =
        positiveElementWeight A hA s.element s.data.1.2.2 (eB r).1) ∧
      (∀ r, HereditaryRestrictionCorresponds A (localSectionSubalgebra A s)
        (Quotient.out (eB r).1).1 (Quotient.out r).1) ∧
      ∃ (J : ClosedStarIdeal (localSectionSubalgebra A s))
        (e : AlgebraDual.{u, u} (ClosedStarIdeal.CStarQuotient J) ≃ₜ
          {x : s.U // x ∈ weightDerivative s.weight (pointOrder s.weight ⟨t, s.data.2.2.1⟩)}),
        (∀ r, r ∈ quotientDualClosedHull J ↔
          eB r ∈ weightDerivative s.weight (pointOrder s.weight ⟨t, s.data.2.2.1⟩)) ∧
        (∀ r, (e r).1 = eB (quotientDualPullback J r)) ∧
        IsSectionQuotientIdentification A s J e ∧
        ∃ ht : (⟨t, s.data.2.2.1⟩ : s.U) ∈
          weightDerivative s.weight (pointOrder s.weight ⟨t, s.data.2.2.1⟩),
        let q := e.symm ⟨⟨t, s.data.2.2.1⟩, ht⟩
        let n := s.weight ⟨t, s.data.2.2.1⟩
        ∃ W : Set (AlgebraDual.{u, u} (ClosedStarIdeal.CStarQuotient J)),
          IsOpen W ∧ q ∈ W ∧
          ∀ r ∈ W, algebraDimension (ClosedStarIdeal.CStarQuotient J) r = (n : ℕ∞) := by
  obtain ⟨eB, hBdim, hBrel, J, e, q, hIdent, hq, hHull, hDiagram⟩ :=
    sectionDerivativeQuotientFullContext_exists A hA t s
  have heq : (e q).1 = (⟨t, s.data.2.2.1⟩ : s.U) := Subtype.ext hq
  have ht : (⟨t, s.data.2.2.1⟩ : s.U) ∈
      weightDerivative s.weight (pointOrder s.weight ⟨t, s.data.2.2.1⟩) := by
    simpa only [heq] using (e q).2
  have htransport : q = e.symm ⟨⟨t, s.data.2.2.1⟩, ht⟩ := by
    apply e.injective
    rw [e.apply_symm_apply]
    exact Subtype.ext heq
  obtain ⟨n, W, _hn, _hWeight, hW, hqW, hHomogeneous⟩ :=
    sectionQuotient_locallyHomogeneous A hA hA t s J e hIdent q hq
  have hdimension : algebraDimension (ClosedStarIdeal.CStarQuotient J) q =
      positiveElementWeight A hA s.element s.data.1.2.2 t := by
    rw [sectionQuotient_dimension_eq_weight A hA hA t s J e hIdent q, hq]
  have hWeight : (n : ℕ∞) = positiveElementWeight A hA s.element s.data.1.2.2 t :=
    (hHomogeneous q hqW).symm.trans hdimension
  have hnExact : n = s.weight ⟨t, s.data.2.2.1⟩ := by
    have h := congrArg ENat.toNat hWeight
    simpa [PositiveLocalSection.weight] using h
  refine ⟨eB, hBdim, hBrel, J, e, hHull, hDiagram, hIdent, ht, W, hW, ?_, ?_⟩
  · simpa only [← htransport] using hqW
  · simpa only [← hnExact] using hHomogeneous

end Papers.PedersenFellMooreRanks
