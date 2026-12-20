module

public import Papers.DixmierSpectra260926319v2.Certificate.PublishedHaarRetraction
public import Papers.DixmierSpectra260926319v2.Certificate.PublishedReducedGroupNuclearity
public import Papers.DixmierSpectra260926319v2.Certificate.SL3DyadicCompactAction

/-!
# Nonnuclearity using the published expectation

Apply the invariant-state expectation to Haar probability on the dyadic
completion. The contractive completely positive retract gives the same
nonnuclearity conclusion on the concrete crossed product.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open MeasureTheory Toolkit.Foundations.Operator.Nuclearity
open scoped CStarAlgebra

local notation "Γ" => SL3Integer
local notation "K" => SL3DyadicCompletion

local instance dyadicPublishedExpectationMeasurable : MeasurableSpace K := borel K
local instance dyadicPublishedExpectationBorel : BorelSpace K := ⟨rfl⟩

noncomputable local instance dyadicPublishedExpectationAction : MulAction Γ K :=
  compactDenseTranslationAction sl3DyadicCompletionMap

local instance dyadicPublishedExpectationContinuous : ContinuousConstSMul Γ K where
  continuous_const_smul g := by
    change Continuous (fun x : K => sl3DyadicCompletionMap g * x)
    exact continuous_const.mul continuous_id

local notation "B" => ReducedPointCrossedProduct Γ K
local notation "G" => ReducedRegularGroupAlgebra Γ

noncomputable local instance dyadicPublishedExpectationCrossedOrder : PartialOrder B :=
  CStarAlgebra.spectralOrder B
local instance dyadicPublishedExpectationCrossedStarOrder : StarOrderedRing B :=
  CStarAlgebra.spectralOrderedRing B
noncomputable local instance dyadicPublishedExpectationGroupOrder : PartialOrder G :=
  CStarAlgebra.spectralOrder G
local instance dyadicPublishedExpectationGroupStarOrder : StarOrderedRing G :=
  CStarAlgebra.spectralOrderedRing G

set_option maxHeartbeats 2400000 in
/-- The concrete nonnuclearity result with the manuscript's proposed
citation for the Haar conditional expectation. -/
theorem sl3DyadicCrossedProduct_not_nuclear_of_published_expectation :
    ¬ HasUniqueCStarTensorNorm.{0, 0} B := by
  let μ := compactNormalizedHaar K
  letI : IsProbabilityMeasure μ := compactNormalizedHaar_isProbabilityMeasure
  obtain ⟨_, _, _, _, hInv, _, _, _⟩ := sl3DyadicCompactAction
  obtain ⟨r, hr, hri, _⟩ :=
    brownOzawa2008_exercise_4_1_4_invariantProbabilityExpectation Γ K μ hInv
  let inc := (reducedRegularGroupInclusion Γ K).toNonUnitalStarAlgHom
  let i : G →CP B := CompletelyPositiveMapClass.toCompletelyPositiveLinearMap inc
  exact not_hasUniqueCStarTensorNorm_of_reducedGroupCPRetract sl3Integer_not_amenable
    i r (NonUnitalStarAlgHom.norm_apply_le inc) hr hri

#print axioms sl3DyadicCrossedProduct_not_nuclear_of_published_expectation

end Papers.DixmierSpectra260926319v2.Certificate
