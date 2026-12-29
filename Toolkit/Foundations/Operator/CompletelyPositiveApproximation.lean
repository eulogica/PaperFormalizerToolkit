module

public import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap

/-!
# Completely positive approximation and retractions

The matrix approximation property models the contractive completely positive
form of nuclearity, for algebras with or without a unit. A contractive completely positive section
and retraction transport finite-set approximations through the same matrix algebra.
-/

@[expose] public section

namespace Toolkit.Foundations.Operator.Nuclearity

open scoped CStarAlgebra ComplexOrder

/-- Finite-set point-norm approximation through finite complex matrix
C*-algebras by contractive completely positive maps. -/
def CompletelyPositiveApproximationProperty (A : Type*) [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] : Prop :=
  ∀ (F : Finset A) (ε : ℝ), 0 < ε →
    ∃ (n : ℕ) (φ : A →CP CStarMatrix (Fin n) (Fin n) ℂ)
      (ψ : CStarMatrix (Fin n) (Fin n) ℂ →CP A),
      (∀ a, ‖φ a‖ ≤ ‖a‖) ∧
      (∀ b, ‖ψ b‖ ≤ ‖b‖) ∧
      ∀ a, a ∈ F → ‖ψ (φ a) - a‖ < ε

private noncomputable def compCP
    {A B D : Type*} [CStarAlgebra A] [CStarAlgebra B] [CStarAlgebra D]
    [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B]
    [PartialOrder D] [StarOrderedRing D] (g : B →CP D) (f : A →CP B) : A →CP D where
  toLinearMap := g.toLinearMap.comp f.toLinearMap
  map_cstarMatrix_nonneg' k M hM := by
    have hf := f.map_cstarMatrix_nonneg' k M hM
    have hg := g.map_cstarMatrix_nonneg' k (M.map f.toLinearMap) hf
    exact hg

/-- The completely positive approximation property passes to a contractive
completely positive retract. -/
theorem CompletelyPositiveApproximationProperty.of_cp_retract
    {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B]
    (h : CompletelyPositiveApproximationProperty B) (i : A →CP B) (r : B →CP A)
    (hi : ∀ x, ‖i x‖ ≤ ‖x‖) (hr : ∀ y, ‖r y‖ ≤ ‖y‖)
    (hri : ∀ x, r (i x) = x) : CompletelyPositiveApproximationProperty A := by
  classical
  intro F ε hε
  obtain ⟨n, φ, ψ, hφ, hψ, hApprox⟩ := h (F.image i) ε hε
  refine ⟨n, compCP φ i, compCP r ψ, ?_, ?_, ?_⟩
  · intro x
    exact (hφ (i x)).trans (hi x)
  · intro y
    exact (hr (ψ y)).trans (hψ y)
  · intro x hx
    have hix : i x ∈ F.image i := Finset.mem_image_of_mem i hx
    change ‖r (ψ (φ (i x))) - x‖ < ε
    calc
      ‖r (ψ (φ (i x))) - x‖ = ‖r (ψ (φ (i x)) - i x)‖ := by rw [map_sub, hri]
      _ ≤ ‖ψ (φ (i x)) - i x‖ := hr _
      _ < ε := hApprox (i x) hix

end Toolkit.Foundations.Operator.Nuclearity
