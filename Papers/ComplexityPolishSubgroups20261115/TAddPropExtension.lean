module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.CanonicalModelFamily
public import Papers.ComplexityPolishSubgroups20261115.Helpers.OperatorExtensionCanonicalInputs
public import Papers.ComplexityPolishSubgroups20261115.Helpers.OperatorExtensionPointclassAssembly

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Topology TopologicalSpace BorelHierarchy CanonicalModels BidualImages
open scoped Ordinal Uniformity

universe u

attribute [local instance] CanonicalModels.instDualAdd CanonicalModels.instDualNorm
  CanonicalModels.instDoubleDualAdd CanonicalModels.instDoubleDualNorm
attribute [local instance] SeparableFrechetSpace.instAddCommGroup SeparableFrechetSpace.instModule
  SeparableFrechetSpace.instUniformSpace SeparableFrechetSpace.instTopologicalSpace
  SeparableFrechetSpace.instFrechetSpace SeparableFrechetSpace.instSeparableSpace
attribute [local instance] boundedImages_model_continuousSMul boundedImages_operator_range_metrizable

variable {E Y : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [SeparableSpace Y]

local instance : BanachTree.FrechetSpace E := realBanachFrechet E
local instance : BanachTree.FrechetSpace Y := realBanachFrechet Y
local instance : PolynormableSpace ℝ Y := LocallyConvexSpace.toPolynormableSpace

-- @node: prop:add-prop-extension
lemma add_prop_extension [SeparableSpace (StrongBidual (StrongBidual E))]
    (A : E →L[ℝ] Y) (hA : Function.Injective A) (hCompact : IsCompactOperator A)
    (η : CountableOrdinal) (hη : 1 ≤ η.val)
    (hPi : IsPi Y (1 + η.val + 2) (range A))
    (hLow : ¬ IsPi Y (1 + η.val + 1) (range A)) :
    Nonempty (CompactOperatorAdditiveExtension A η) := by
  let _ : SeparableSpace (StrongBidual E) := separableSpace_of_separable_bidual (StrongBidual E)
  let _ : SeparableSpace E := separableSpace_of_separable_bidual E
  let M := canonicalModel A hA
  let X := M.model31.N η
  let r := M.model31.r η
  let v := operatorModelToAmbient A hA M η
  have hr := M.model31.r_injective η
  have hv := operatorModelToAmbient_injective A hA M η
  have hFactor := operatorModelToAmbient_comp_r A hA M η
  have hFirst := operatorExtension_first_canonical_transpose_eq_univ A hA η hPi
  have hW := isClosed_model_bidual_sum_of_full_first_transpose X r hr hFirst
  exact compactOperatorAdditiveExtension_of_model A η X r v hr hv hFactor hCompact hW
    (fun b ↦ operatorExtension_canonical_slice_isPi A hA η hη inferInstance b) hLow

end Papers.ComplexityPolishSubgroups20261115
