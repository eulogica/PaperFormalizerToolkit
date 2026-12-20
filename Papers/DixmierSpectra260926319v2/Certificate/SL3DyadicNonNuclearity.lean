module

public import Papers.DixmierSpectra260926319v2.Certificate.CompactTranslationPointNormContinuity
public import Papers.DixmierSpectra260926319v2.Certificate.PublishedReducedGroupNuclearity
public import Papers.DixmierSpectra260926319v2.Certificate.ReducedPointHaarRetractionCP
public import Papers.DixmierSpectra260926319v2.Certificate.SL3DyadicCompactAction

/-!
# Nonnuclearity of the dyadic reduced crossed product

The regular group algebra is a contractive completely positive retract.
The separately named Choi–Effros–Kirchberg, Lance, and Property (T)
results give the obstruction to nuclearity.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open MeasureTheory Toolkit.Foundations.Operator.Nuclearity
open scoped CStarAlgebra

local notation "Γ" => SL3Integer
local notation "K" => SL3DyadicCompletion

local instance sl3NonnuclearityMeasurableSpace : MeasurableSpace K := borel K
local instance sl3NonnuclearityBorelSpace : BorelSpace K := ⟨rfl⟩

noncomputable local instance sl3NonnuclearityAction : MulAction Γ K :=
  compactDenseTranslationAction sl3DyadicCompletionMap

local instance sl3NonnuclearityContinuousAction : ContinuousConstSMul Γ K where
  continuous_const_smul g := by
    change Continuous (fun x : K => sl3DyadicCompletionMap g * x)
    exact continuous_const.mul continuous_id

local notation "B" => ReducedPointCrossedProduct Γ K
local notation "G" => ReducedRegularGroupAlgebra Γ
local notation "Op" => CrossedPointL2 Γ →L[ℂ] CrossedPointL2 Γ

noncomputable local instance sl3NonnuclearityCrossedOrder : PartialOrder B := CStarAlgebra.spectralOrder B
local instance sl3NonnuclearityCrossedStarOrder : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
noncomputable local instance sl3NonnuclearityGroupOrder : PartialOrder G := CStarAlgebra.spectralOrder G
local instance sl3NonnuclearityGroupStarOrder : StarOrderedRing G := CStarAlgebra.spectralOrderedRing G
noncomputable local instance sl3NonnuclearityOperatorOrder : PartialOrder Op := CStarAlgebra.spectralOrder Op
local instance sl3NonnuclearityOperatorStarOrder : StarOrderedRing Op := CStarAlgebra.spectralOrderedRing Op

set_option maxHeartbeats 2400000 in
/-- The reduced crossed product for the concrete dyadic action is nonnuclear. -/
theorem sl3DyadicCrossedProduct_not_nuclear :
    ¬ HasUniqueCStarTensorNorm.{0, 0} B := by
  let μ := compactNormalizedHaar K
  letI : IsProbabilityMeasure μ := compactNormalizedHaar_isProbabilityMeasure
  obtain ⟨_, _, _, _, hInv, _, _, _⟩ := sl3DyadicCompactAction
  have hContinuous (b : B) :
      Continuous (fun x : K => reducedPointCrossedRepresentation Γ K x b) :=
    continuous_reducedPointCrossedRepresentation_of_mul sl3DyadicCompletionMap
      (fun _ _ => rfl) b
  let inc := (reducedRegularGroupInclusion Γ K).toNonUnitalStarAlgHom
  let i : G →CP B := CompletelyPositiveMapClass.toCompletelyPositiveLinearMap inc
  let r : B →CP G := reducedPointHaarRetractionCP Γ K μ hInv hContinuous
  refine not_hasUniqueCStarTensorNorm_of_reducedGroupCPRetract sl3Integer_not_amenable
    i r ?_ ?_ ?_
  · intro a
    exact NonUnitalStarAlgHom.norm_apply_le inc a
  · intro b
    exact norm_reducedPointHaarRetraction_le Γ K μ hInv b
  · intro a
    exact reducedPointHaarRetraction_inclusion Γ K μ hInv a

end Papers.DixmierSpectra260926319v2.Certificate
