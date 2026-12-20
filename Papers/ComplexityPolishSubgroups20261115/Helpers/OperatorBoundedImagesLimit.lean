module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.OperatorBoundedImages
public import Papers.ComplexityPolishSubgroups20261115.Helpers.OperatorRangeInverseCriterion

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Order Topology TopologicalSpace BorelHierarchy
open scoped Ordinal Uniformity

universe u

attribute [local instance] CanonicalModels.instDualAdd CanonicalModels.instDualNorm
  CanonicalModels.instDoubleDualAdd CanonicalModels.instDoubleDualNorm

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [AddCommGroup F] [Module ℝ F] [UniformSpace F] [BanachTree.FrechetSpace F]
  [TopologicalSpace.SeparableSpace F]

/-- At a nonzero limit, the inverse bound and the improved ambient range bound
already give the required multiplicative class for the image of any closed set. -/
theorem isPi_bounded_image_limit
    [TopologicalSpace.SeparableSpace (StrongDual ℝ (StrongDual ℝ E))]
    (A : E →L[ℝ] F) (hA : Function.Injective A) (θ : CountableOrdinal)
    (hLim : IsSuccLimit θ.val) (hPi : IsPi F (1 + θ.val + 1) (range A))
    {C : Set E} (hC : IsClosed C) : IsPi F (1 + θ.val) (A '' C) := by
  let _ : TopologicalSpace.SeparableSpace E := separableSpace_of_separable_bidual E
  let _ : (𝓤 F).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  let _ : PolishSpace F := inferInstance
  let _ : PolishSpace E := inferInstance
  have hCriterion := operator_range_inverse_criterion A hA θ
  exact isPi_image_of_closed_inverse_and_range hA θ (hCriterion.1.mp hPi)
    (hCriterion.2 (Or.inr hLim) hPi) hC

end Papers.ComplexityPolishSubgroups20261115
