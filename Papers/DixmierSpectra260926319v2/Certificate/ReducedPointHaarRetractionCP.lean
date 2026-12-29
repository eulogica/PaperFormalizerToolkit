module

public import Papers.DixmierSpectra260926319v2.Certificate.HaarOperatorIntegralPositive
public import Papers.DixmierSpectra260926319v2.Certificate.ReducedPointHaarRetraction
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# The average over the points is completely positive

The average of the point representations with respect to an invariant probability measure is a
completely positive retraction of the reduced crossed product onto the reduced group algebra. -/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open MeasureTheory Toolkit.Foundations.Operator
open scoped CStarAlgebra InnerProductSpace ComplexOrder

variable (Γ X : Type*) [Group Γ] [MulAction Γ X] [TopologicalSpace X] [CompactSpace X]
  [ContinuousConstSMul Γ X] [MeasurableSpace X] [BorelSpace X]

local notation "A" => ReducedPointCrossedProduct Γ X
local notation "Op" => CrossedPointL2 Γ →L[ℂ] CrossedPointL2 Γ
local notation "G" => ReducedRegularGroupAlgebra Γ

variable (μ : Measure X) [IsProbabilityMeasure μ]
  [PartialOrder (ReducedPointCrossedProduct Γ X)]
  [StarOrderedRing (ReducedPointCrossedProduct Γ X)]
  [PartialOrder (CrossedPointL2 Γ →L[ℂ] CrossedPointL2 Γ)]
  [StarOrderedRing (CrossedPointL2 Γ →L[ℂ] CrossedPointL2 Γ)]

set_option maxHeartbeats 2200000 in
/-- Averaging over the points preserves positivity of matrices. The matrix coefficients of the
average are integrals of matrix coefficients of the point representations, so no norm continuity of
these representations is needed. -/
theorem cstarMatrix_map_nonneg_reducedPointHaarAverage
    (n : ℕ) (M : CStarMatrix (Fin n) (Fin n) A) (hM : 0 ≤ M) :
    0 ≤ M.map (reducedPointHaarAverage Γ X μ) := by
  refine (nonneg_iff_inner_nonneg _).mpr fun ξ ↦ ?_
  let ρ := reducedPointCrossedRepresentation Γ X
  have hPos (x : X) : 0 ≤ ∑ i, ∑ j, ⟪ξ i, ρ x (M i j) (ξ j)⟫_ℂ :=
    (nonneg_iff_inner_nonneg (M.map (ρ x))).mp
      (map_nonneg (CStarMatrix.mapₙₐ (ρ x).toNonUnitalStarAlgHom) hM) ξ
  have hInt (i j : Fin n) : Integrable (fun x ↦ ⟪ξ i, ρ x (M i j) (ξ j)⟫_ℂ) μ :=
    (integrable_reducedPointCrossedRepresentation_apply Γ X μ (M i j) (ξ j)).const_inner (ξ i)
  have hSum : ∑ i, ∑ j, ⟪ξ i, M.map (reducedPointHaarAverage Γ X μ) i j (ξ j)⟫_ℂ =
      ∫ x, ∑ i, ∑ j, ⟪ξ i, ρ x (M i j) (ξ j)⟫_ℂ ∂μ := by
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hInt i j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ hInt i j]
    exact Finset.sum_congr rfl fun j _ ↦ (integral_inner
      (integrable_reducedPointCrossedRepresentation_apply Γ X μ (M i j) (ξ j)) (ξ i)).symm
  rw [hSum]
  exact integral_nonneg hPos

variable [PartialOrder (ReducedRegularGroupAlgebra Γ)]
  [StarOrderedRing (ReducedRegularGroupAlgebra Γ)]

set_option maxHeartbeats 2200000 in
/-- The closed-range Haar retraction is completely positive. -/
noncomputable def reducedPointHaarRetractionCP
    (hInv : ∀ t : Γ, MeasurePreserving (fun x : X => t • x) μ μ) :
    A →CP G where
  toLinearMap := reducedPointHaarRetraction Γ X μ hInv
  map_cstarMatrix_nonneg' n M hM := by
    let inc : G →⋆ₙₐ[ℂ] Op := (reducedRegularGroupSubalgebra Γ).subtype.toNonUnitalStarAlgHom
    have hInc : Function.Injective inc := by
      intro S T h
      exact Subtype.ext h
    refine cstarMatrix_nonneg_of_injective_star_hom_map_nonneg inc hInc ?_
    have hEntry :
        (M.map (reducedPointHaarRetraction Γ X μ hInv)).map inc =
          M.map (reducedPointHaarAverage Γ X μ) := by
      apply CStarMatrix.ext
      intro i j
      rfl
    rw [hEntry]
    exact cstarMatrix_map_nonneg_reducedPointHaarAverage Γ X μ n M hM

#print axioms reducedPointHaarRetractionCP

end Papers.DixmierSpectra260926319v2.Certificate
