module

public import Papers.DixmierSpectra260926319v2.Certificate.HaarOperatorIntegralPositive
public import Papers.DixmierSpectra260926319v2.Certificate.ReducedPointHaarRetraction

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open MeasureTheory
open scoped CStarAlgebra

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
theorem cstarMatrix_map_nonneg_reducedPointHaarAverage
    (hContinuous : ∀ b : A, Continuous (fun x : X => reducedPointCrossedRepresentation Γ X x b))
    (n : ℕ) (M : CStarMatrix (Fin n) (Fin n) A) (hM : 0 ≤ M) :
    0 ≤ M.map (reducedPointHaarAverage Γ X μ) := by
  let ρ := reducedPointCrossedRepresentation Γ X
  let Φ := reducedPointHaarAverage Γ X μ
  have hΦ (b : A) : Φ b = ∫ x, ρ x b ∂μ :=
    operator_eq_integral_of_integral_apply (μ := μ) (fun x b => ρ x b) hContinuous
      (fun b => Φ b) (reducedPointHaarAverage_apply Γ X μ) b
  exact cstarMatrix_map_nonneg_of_representation_integral (μ := μ) ρ hContinuous Φ hΦ n M hM

variable [PartialOrder (ReducedRegularGroupAlgebra Γ)]
  [StarOrderedRing (ReducedRegularGroupAlgebra Γ)]

set_option maxHeartbeats 2200000 in
/-- The closed-range Haar retraction is completely positive. -/
noncomputable def reducedPointHaarRetractionCP
    (hInv : ∀ t : Γ, MeasurePreserving (fun x : X => t • x) μ μ)
    (hContinuous : ∀ b : A, Continuous (fun x : X => reducedPointCrossedRepresentation Γ X x b)) :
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
    exact cstarMatrix_map_nonneg_reducedPointHaarAverage Γ X μ hContinuous n M hM

#print axioms reducedPointHaarRetractionCP

end Papers.DixmierSpectra260926319v2.Certificate
