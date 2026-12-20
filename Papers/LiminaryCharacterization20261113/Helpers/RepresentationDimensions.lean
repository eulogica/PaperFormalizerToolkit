module
public import Mathlib.Data.ENat.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Papers.LiminaryCharacterization20261113.Helpers.WeightedSpaces
public import Papers.LiminaryCharacterization20261113.Helpers.Representations

/-!
# Hilbert dimensions and represented closed-range dimensions

Finite dimensions are recorded as natural numbers and every infinite Hilbert dimension as
`⊤ : ℕ∞`. The definition is independent of the choice of a unitarily equivalent carrier.
-/

@[expose] public section

universe u v

namespace Papers.LiminaryCharacterization20261113.Helpers

/-- For [a complex inner-product space H](hyp:H), its [extended Hilbert dimension](goal)
is its usual dimension when finite and infinity otherwise. -/
noncomputable def hilbertDimension (H : Type v) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] : RepresentationDimensionValue := by
  classical
  exact if FiniteDimensional ℂ H then (Module.finrank ℂ H : ℕ∞) else ⊤

/-- For [an irreducible Hilbert-space representation π](hyp:π) and [an algebra element
a](hyp:a), the [closed-range dimension](goal) is the extended Hilbert dimension of the
closure of the range of the operator representing a. -/
noncomputable def HilbertRepresentation.closedRangeDimension {A : Type u}
    [NonUnitalCStarAlgebra A] (π : HilbertRepresentation.{u, v} A) (a : A) : ℕ∞ :=
  hilbertDimension ((LinearMap.range (π.ρ a).toLinearMap).topologicalClosure)

/-- [Complex inner-product spaces related by a complex linear isomorphism have equal
extended Hilbert dimensions](goal). -/
theorem hilbertDimension_eq_of_equiv {H K : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (e : H ≃ₗ[ℂ] K) :
    hilbertDimension H = hilbertDimension K := by
  classical
  have hfinite : FiniteDimensional ℂ H ↔ FiniteDimensional ℂ K :=
    ⟨fun _ ↦ e.finiteDimensional, fun _ ↦ e.symm.finiteDimensional⟩
  unfold hilbertDimension
  rw [hfinite, e.finrank_eq]

/-- If [two irreducible representations are unitarily equivalent](hyp:h), then
[the operators representing any given algebra element have equal closed-range dimensions](goal). -/
theorem HilbertRepresentation.closedRangeDimension_eq_of_unitaryEquivalent
    {A : Type u} [NonUnitalCStarAlgebra A]
    {π σ : HilbertRepresentation.{u, v} A}
    (h : π.UnitaryEquivalent σ) (a : A) :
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
  exact hilbertDimension_eq_of_equiv
    (U.toLinearEquiv.ofSubmodules P.topologicalClosure Q.topologicalClosure hclosure)

/-- [A complex linear subspace has positive extended Hilbert dimension if and only if
it is not the zero subspace](goal). -/
theorem hilbertDimension_pos_iff_ne_bot {H : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (V : Submodule ℂ H) :
    0 < hilbertDimension V ↔ V ≠ ⊥ := by
  classical
  unfold hilbertDimension
  by_cases hfd : FiniteDimensional ℂ V
  · simp [hfd, Module.finrank_pos_iff, Submodule.nontrivial_iff_ne_bot]
  · simp only [if_neg hfd, ENat.top_pos, true_iff]
    intro hV
    subst V
    exact hfd inferInstance

/-- [The operator representing an algebra element has positive closed-range dimension
if and only if that operator is nonzero](goal). -/
theorem HilbertRepresentation.closedRangeDimension_pos_iff_nonzero
    {A : Type u} [NonUnitalCStarAlgebra A]
    (π : HilbertRepresentation.{u, v} A) (a : A) :
    0 < π.closedRangeDimension a ↔ π.ρ a ≠ 0 := by
  rw [closedRangeDimension, hilbertDimension_pos_iff_ne_bot]
  constructor
  · intro hclosure hzero
    have hrange : LinearMap.range (π.ρ a).toLinearMap = ⊥ := by
      rw [hzero]
      simp
    have hclosure0 : (LinearMap.range (π.ρ a).toLinearMap).topologicalClosure = ⊥ := by
      rw [hrange]
      simp
    exact hclosure hclosure0
  · intro hne hclosure
    have hrange_le : LinearMap.range (π.ρ a).toLinearMap ≤ ⊥ := by
      calc
        LinearMap.range (π.ρ a).toLinearMap ≤
            (LinearMap.range (π.ρ a).toLinearMap).topologicalClosure :=
          Submodule.le_topologicalClosure _
        _ = ⊥ := hclosure
    have hrange : LinearMap.range (π.ρ a).toLinearMap = ⊥ :=
      le_antisymm hrange_le bot_le
    have hmap0 : (π.ρ a).toLinearMap = 0 := LinearMap.range_eq_bot.mp hrange
    apply hne
    apply ContinuousLinearMap.ext
    intro x
    exact congrArg (fun f : π.H →ₗ[ℂ] π.H ↦ f x) hmap0

/-- For [a unitary-equivalence class t of irreducible representations](hyp:t), its
[representation dimension](goal) is the extended Hilbert dimension of any representative's
Hilbert space. -/
noncomputable def representationDimension {A : Type u} [NonUnitalCStarAlgebra A]
    (t : AlgebraDual.{u, v} A) : RepresentationDimensionValue :=
  Quotient.lift (fun π : HilbertRepresentation.{u, v} A ↦ hilbertDimension π.H)
    (by
      intro π σ h
      obtain ⟨U, _⟩ := h
      exact hilbertDimension_eq_of_equiv U.toLinearEquiv) t

/-- For [an algebra element a](hyp:a) and [a unitary-equivalence class t of irreducible
representations](hyp:t), the [represented rank of a at t](goal) is the extended Hilbert
dimension of the closure of the range of the operator representing a in any representative. -/
noncomputable def elementRank {A : Type u} [NonUnitalCStarAlgebra A]
    (a : A) (t : AlgebraDual.{u, v} A) : OperatorRankValue :=
  Quotient.lift (fun π : HilbertRepresentation.{u, v} A ↦ π.closedRangeDimension a)
    (by
      intro π σ h
      exact HilbertRepresentation.closedRangeDimension_eq_of_unitaryEquivalent h a) t

/-- [The dimension of the unitary-equivalence class of an irreducible representation
equals the extended Hilbert dimension of its Hilbert space](goal). -/
theorem representationDimension_mk {A : Type u} [NonUnitalCStarAlgebra A]
    (π : HilbertRepresentation.{u, v} A) :
    representationDimension (Quotient.mk _ π) = hilbertDimension π.H := rfl

/-- [The rank of an algebra element at the unitary-equivalence class of an irreducible
representation equals the closed-range dimension of its operator in that representation](goal). -/
theorem elementRank_mk {A : Type u} [NonUnitalCStarAlgebra A]
    (a : A) (π : HilbertRepresentation.{u, v} A) :
    elementRank a (Quotient.mk _ π) = π.closedRangeDimension a := rfl

end Papers.LiminaryCharacterization20261113.Helpers
