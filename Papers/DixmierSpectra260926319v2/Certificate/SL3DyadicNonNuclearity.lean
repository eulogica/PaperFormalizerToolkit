module

public import Papers.DixmierSpectra260926319v2.Certificate.PublishedReducedGroupNuclearity
public import Papers.DixmierSpectra260926319v2.Certificate.ReducedPointHaarRetractionCP
public import Papers.DixmierSpectra260926319v2.Certificate.SL3DyadicCompactAction

/-!
# Nonnuclearity of the dyadic reduced crossed product

The average over the points is an equivariant contraction onto the regular group
algebra, so that nuclearity would make SL₃(ℤ) amenable. The property (T) of SL₃(ℤ)
excludes this.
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

noncomputable local instance sl3NonnuclearityCrossedOrder : PartialOrder B := CStarAlgebra.spectralOrder B
local instance sl3NonnuclearityCrossedStarOrder : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
noncomputable local instance sl3NonnuclearityGroupOrder : PartialOrder G := CStarAlgebra.spectralOrder G
local instance sl3NonnuclearityGroupStarOrder : StarOrderedRing G := CStarAlgebra.spectralOrderedRing G

set_option maxHeartbeats 2400000 in
/-- The reduced crossed product for the concrete dyadic action is nonnuclear. -/
theorem sl3DyadicCrossedProduct_not_nuclear :
    ¬ HasUniqueCStarTensorNorm.{0, 0} B := by
  let μ := compactNormalizedHaar K
  let _ : IsProbabilityMeasure μ := compactNormalizedHaar_isProbabilityMeasure
  obtain ⟨_, _, _, _, hInv, _, _, _⟩ := sl3DyadicCompactAction
  exact not_hasUniqueCStarTensorNorm_of_expectation sl3Integer_not_amenable μ hInv
    (reducedPointHaarRetractionCP Γ K μ hInv) (norm_reducedPointHaarRetraction_le Γ K μ hInv)
    (reducedPointHaarRetraction_inclusion Γ K μ hInv) (reducedPointHaarAverage_monomial Γ K μ hInv)

end Papers.DixmierSpectra260926319v2.Certificate
