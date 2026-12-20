module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.PolishEmbeddingGDelta
public import Mathlib.Topology.Algebra.GroupCompletion
public import Mathlib.Topology.MetricSpace.Completion
public import Mathlib.Topology.Metrizable.Uniformity
public import Mathlib.Topology.Baire.CompleteMetrizable

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Filter Topology TopologicalSpace
open scoped Uniformity

/-- A completely metrizable additive uniform group is complete for its
given uniformity. Its image in the completion is a dense Gδ subgroup. -/
theorem completeSpace_of_completelyMetrizable_addUniformGroup {A : Type*}
    [AddGroup A] [UniformSpace A] [IsUniformAddGroup A] [IsCompletelyMetrizableSpace A] :
    CompleteSpace A := by
  let _ : (𝓤 A).IsCountablyGenerated := by
    rw [uniformity_eq_comap_nhds_zero]
    infer_instance
  let _ : MetricSpace A := UniformSpace.metricSpace A
  let C := UniformSpace.Completion A
  let f : A →+ C := UniformSpace.Completion.toCompl
  have hf : IsUniformEmbedding f := UniformSpace.Completion.isUniformEmbedding_coe A
  have hd : DenseRange f := UniformSpace.Completion.denseRange_coe
  have hG : IsGδ (range f) := isGδ_range_of_dense_isInducing hf.isEmbedding.isInducing hd
  have hSurj : Function.Surjective f := by
    intro y
    let g : C → C := fun x ↦ y + x
    have hg : Continuous g := continuous_const.add continuous_id
    have hG' : IsGδ (g ⁻¹' range f) := hG.preimage hg
    have hd' : Dense (g ⁻¹' range f) := hd.preimage (isOpenMap_add_left y)
    obtain ⟨x, hx, hx'⟩ := (Dense.inter_of_Gδ hG hG' hd hd').nonempty
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ : ∃ b, f b = y + x := hx'
    exact ⟨b - a, by rw [map_sub, hb, ha, add_sub_cancel_right]⟩
  exact hf.isUniformInducing.completeSpace_congr hSurj |>.2 inferInstance

/-- The uniformity of a completely metrizable commutative topological
group is complete. -/
theorem completeSpace_rightUniformSpace_of_commPolish {G : Type*}
    [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [IsCompletelyMetrizableSpace G] :
    @CompleteSpace G (IsTopologicalGroup.rightUniformSpace G) := by
  let _ : UniformSpace G := IsTopologicalGroup.rightUniformSpace G
  let _ : IsUniformGroup G := isUniformGroup_of_commGroup
  let _ : IsUniformAddGroup (Additive G) :=
    ⟨by
      change UniformContinuous (fun p : G × G ↦ p.1 / p.2)
      exact uniformContinuous_div⟩
  let _ : IsCompletelyMetrizableSpace (Additive G) := ‹IsCompletelyMetrizableSpace G›
  change CompleteSpace (Additive G)
  exact completeSpace_of_completelyMetrizable_addUniformGroup

end Papers.ComplexityPolishSubgroups20261115
