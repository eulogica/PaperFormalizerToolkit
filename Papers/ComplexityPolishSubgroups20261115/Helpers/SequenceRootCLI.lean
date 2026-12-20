module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceRootInvariantMetric
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceLengthRootTopology

/-!
# Complete invariant metrics on the actual S/D ambient range subgroups

The target topology is the intrinsic topology of the existing continuous-injective
range constructor. Pullback through its actual inverse group equivalence preserves
both the chosen metric and all three witness properties. The concrete L1/BV graph
witnesses discharge the domain premise. Original ambient-topology transport is
proved by equality elimination, not assumed as an extra source result.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Topology TopologicalSpace
open SequenceGroups

namespace PolishSubgroup

section InjectiveRange

variable {A Z : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [PolishSpace A]
  [Group Z] [tZ : TopologicalSpace Z] [IsTopologicalGroup Z] [PolishSpace Z]

theorem ofContinuousInjectiveHom_hasCompatibleCompleteLeftInvariantMetric
    (f : Z →* A) (hf : Continuous f) (hi : Function.Injective f)
    (hZ : HasCompatibleCompleteLeftInvariantMetric Z) :
    @HasCompatibleCompleteLeftInvariantMetric (ofContinuousInjectiveHom f hf hi).subgroup
      inferInstance (ofContinuousInjectiveHom f hf hi).topology := by
  let e : Z ≃* f.range := MonoidHom.ofInjective hi
  change @HasCompatibleCompleteLeftInvariantMetric f.range inferInstance (induced e.symm tZ)
  obtain ⟨m, ht, hc, hl⟩ := hZ
  let n : MetricSpace f.range := MetricSpace.induced e.symm e.symm.injective m
  refine ⟨n, ?_, ?_, ?_⟩
  · change induced e.symm m.toUniformSpace.toTopologicalSpace = induced e.symm tZ
    rw [ht]
  · let : MetricSpace Z := m
    let : MetricSpace f.range := n
    let : UniformSpace Z := m.toUniformSpace
    let : UniformSpace f.range := n.toUniformSpace
    have he : Isometry (e.symm : f.range → Z) := by intro x y; rfl
    exact (he.isUniformInducing.completeSpace_congr e.symm.surjective).2 hc
  · let : MetricSpace Z := m
    let : MetricSpace f.range := n
    intro c
    apply isometry_iff_dist_eq.2
    intro x y
    change dist (e.symm (c * x)) (e.symm (c * y)) = dist (e.symm x) (e.symm y)
    rw [map_mul, map_mul]
    exact (hl (e.symm c)).dist_eq (e.symm x) (e.symm y)

end InjectiveRange

section AmbientTransport

variable {A : Type*} [Group A] {t u : TopologicalSpace A}
  [htg : @IsTopologicalGroup A t inferInstance] [htp : @PolishSpace A t]
  [hug : @IsTopologicalGroup A u inferInstance] [hup : @PolishSpace A u]

theorem transportAmbientTopology_hasCompatibleCompleteLeftInvariantMetric (e : u = t)
    (K : @PolishSubgroup A _ u hug hup)
    (hK : @HasCompatibleCompleteLeftInvariantMetric
      (@PolishSubgroup.subgroup A _ u hug hup K) inferInstance
      (@PolishSubgroup.topology A _ u hug hup K)) :
    @HasCompatibleCompleteLeftInvariantMetric
      (@PolishSubgroup.subgroup A _ t htg htp (transportAmbientTopology e K)) inferInstance
      (@PolishSubgroup.topology A _ t htg htp (transportAmbientTopology e K)) := by
  cases e
  exact hK

end AmbientTransport
end PolishSubgroup

namespace SequenceGroups.CofinalSystem

section Normed

variable (s : CofinalSystem) {G E : Type*} [NormedCommGroup G] [NormedCommGroup E]
  [CompleteSpace G] [SeparableSpace G] [CompleteSpace E] [SeparableSpace E]
  {α : CountableOrdinal} (hα : α.val ≠ 0) (ρ : E →* (ℕ → G))

theorem rootGraphPolishSubgroup_hasCompatibleCompleteLeftInvariantMetric
    (hρ : ∀ n : ℕ, Continuous (fun e : E ↦ ρ e n)) (hi : Function.Injective ρ) :
    @HasCompatibleCompleteLeftInvariantMetric (s.rootGraphPolishSubgroup hα ρ hρ hi).subgroup
      inferInstance (s.rootGraphPolishSubgroup hα ρ hρ hi).topology := by
  have := s.rootGraphPolish hα ρ hρ
  exact PolishSubgroup.ofContinuousInjectiveHom_hasCompatibleCompleteLeftInvariantMetric
    (s.rootGraphProjection hα ρ) (s.continuous_rootGraphProjection hα ρ)
    (s.rootGraphProjection_injective hα ρ hi)
    (s.rootGraph_hasCompatibleCompleteLeftInvariantMetric hα ρ hρ)

omit [NormedCommGroup E] [CompleteSpace E] [SeparableSpace E] in
 theorem summableRootPolishSubgroup_hasCompatibleCompleteLeftInvariantMetric :
    @HasCompatibleCompleteLeftInvariantMetric (s.summableRootPolishSubgroup (G := G) hα).subgroup
      inferInstance (s.summableRootPolishSubgroup (G := G) hα).topology :=
  s.rootGraphPolishSubgroup_hasCompatibleCompleteLeftInvariantMetric hα (l1RowHom G)
    (fun n ↦ (l1Row_lipschitz_eval G n).continuous) (l1RowHom_injective G)

omit [NormedCommGroup E] [CompleteSpace E] [SeparableSpace E] in
 theorem variationRootPolishSubgroup_hasCompatibleCompleteLeftInvariantMetric :
    @HasCompatibleCompleteLeftInvariantMetric (s.variationRootPolishSubgroup (G := G) hα).subgroup
      inferInstance (s.variationRootPolishSubgroup (G := G) hα).topology :=
  s.rootGraphPolishSubgroup_hasCompatibleCompleteLeftInvariantMetric hα (bvRowHom G)
    (continuous_bvRowHom_coordinate G) (bvRowHom_injective G)

end Normed

section OriginalLength

variable (G : Type*) [CommGroup G] [t : TopologicalSpace G] [IsTopologicalGroup G]
  [PolishSpace G] (L : GroupNorm G) (h : CompatibleCompleteGroupNorm L)
  (s : CofinalSystem) {α : CountableOrdinal} (hα : α.val ≠ 0)

theorem lengthSummableRootPolishSubgroup_hasCompatibleCompleteLeftInvariantMetric :
    @HasCompatibleCompleteLeftInvariantMetric
      (s.lengthSummableRootPolishSubgroup L h hα).subgroup inferInstance
      (s.lengthSummableRootPolishSubgroup L h hα).topology := by
  have hg := @SeminormedCommGroup.toIsTopologicalGroup G
    (lengthNormedGroup G L h).toSeminormedCommGroup
  have hp := lengthNormedGroup_polish G L h
  have hs := lengthNormedGroup_separable G L h
  let : NormedCommGroup G := lengthNormedGroup G L h
  let : CompleteSpace G := lengthNormedGroup_complete G L h
  have hk := s.summableRootPolishSubgroup_hasCompatibleCompleteLeftInvariantMetric
    (G := G) hα
  unfold lengthSummableRootPolishSubgroup
  exact PolishSubgroup.transportAmbientTopology_hasCompatibleCompleteLeftInvariantMetric
    (s.lengthAmbientTopology_eq L h (α := α)) _ hk

theorem lengthVariationRootPolishSubgroup_hasCompatibleCompleteLeftInvariantMetric :
    @HasCompatibleCompleteLeftInvariantMetric
      (s.lengthVariationRootPolishSubgroup L h hα).subgroup inferInstance
      (s.lengthVariationRootPolishSubgroup L h hα).topology := by
  have hg := @SeminormedCommGroup.toIsTopologicalGroup G
    (lengthNormedGroup G L h).toSeminormedCommGroup
  have hp := lengthNormedGroup_polish G L h
  have hs := lengthNormedGroup_separable G L h
  let : NormedCommGroup G := lengthNormedGroup G L h
  let : CompleteSpace G := lengthNormedGroup_complete G L h
  have hk := s.variationRootPolishSubgroup_hasCompatibleCompleteLeftInvariantMetric
    (G := G) hα
  unfold lengthVariationRootPolishSubgroup
  exact PolishSubgroup.transportAmbientTopology_hasCompatibleCompleteLeftInvariantMetric
    (s.lengthAmbientTopology_eq L h (α := α)) _ hk

end OriginalLength
end SequenceGroups.CofinalSystem
end Papers.ComplexityPolishSubgroups20261115
