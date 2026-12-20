module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachTreeBeforeFrechet
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
public import Mathlib.Topology.MetricSpace.Polish

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115

open Filter Topology TopologicalSpace
open scoped Uniformity

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
  [BanachTree.FrechetSpace E]

/-- The ordinary quotient topology of a closed real subspace is induced by a
complete metrizable locally convex additive uniformity. -/
theorem frechetSpace_closedQuotient (K : Submodule ℝ E) (hK : IsClosed (K : Set E)) :
    let : UniformSpace (E ⧸ K) := IsTopologicalAddGroup.rightUniformSpace (E ⧸ K)
    BanachTree.FrechetSpace (E ⧸ K) := by
  let : IsClosed (K : Set E) := hK
  let : FirstCountableTopology (E ⧸ K) :=
    inferInstanceAs (FirstCountableTopology (E ⧸ K.toAddSubgroup))
  let : UniformSpace (E ⧸ K) := IsTopologicalAddGroup.rightUniformSpace (E ⧸ K)
  let : IsUniformAddGroup (E ⧸ K) := isUniformAddGroup_of_addCommGroup
  let : (𝓤 (E ⧸ K)).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  refine
    { toIsUniformAddGroup := inferInstance
      toContinuousSMul := inferInstance
      toCompleteSpace := QuotientAddGroup.completeSpace_right E K.toAddSubgroup
      toMetrizableSpace := inferInstance
      toLocallyConvexSpace := ?_ }
  have hQ := K.isOpenQuotientMap_mkQL
  have hMap : Filter.map K.mkQL (𝓝 (0 : E)) = 𝓝 (0 : E ⧸ K) := by
    simpa using hQ.map_nhds_eq (0 : E)
  apply (locallyConvexSpace_iff_exists_convex_subset_zero ℝ (E ⧸ K)).mpr
  intro U hU
  have hPre : K.mkQL ⁻¹' U ∈ 𝓝 (0 : E) := by
    rw [← hMap] at hU
    exact hU
  obtain ⟨S, hS, hConvex, hSub⟩ :=
    ((locallyConvexSpace_iff_exists_convex_subset_zero ℝ E).mp
      (inferInstance : LocallyConvexSpace ℝ E)) _ hPre
  refine ⟨K.mkQL '' S, ?_, hConvex.linear_image K.mkQL.toLinearMap, Set.image_subset_iff.mpr hSub⟩
  rw [← hMap, Filter.mem_map]
  exact mem_of_superset hS (Set.subset_preimage_image K.mkQL S)

end Papers.ComplexityPolishSubgroups20261115
