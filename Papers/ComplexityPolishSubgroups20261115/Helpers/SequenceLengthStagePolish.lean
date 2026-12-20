module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceRootCLI
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceBeforeCLI
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceBeforePolish
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceStagePolish

/-!
# Original fixed-length stage and projective-before Polish subgroups

The chosen complete invariant length metric has precisely the original topology.
These constructors retain the actual stage and intersection carriers and transport
only the ambient topology presentation. Their intrinsic topologies are the actual
q-generated topologies of that same metric realization; HEq below records the
carrier transport explicitly. Complete invariant metrics are constructed locally.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Topology TopologicalSpace
open SequenceGroups

namespace PolishSubgroup

variable {A : Type*} [Group A] {t u : TopologicalSpace A}
  [htg : @IsTopologicalGroup A t inferInstance] [htp : @PolishSpace A t]
  [hug : @IsTopologicalGroup A u inferInstance] [hup : @PolishSpace A u]

theorem transportAmbientTopology_topology_heq (e : u = t)
    (K : @PolishSubgroup A _ u hug hup) :
    HEq (@PolishSubgroup.topology A _ t htg htp (transportAmbientTopology e K))
      (@PolishSubgroup.topology A _ u hug hup K) := by
  cases e
  rfl

end PolishSubgroup

namespace SequenceGroups.CofinalSystem

variable (s : CofinalSystem) {G : Type*} [CommGroup G] [t : TopologicalSpace G]
  [IsTopologicalGroup G] [PolishSpace G] (L : GroupNorm G)
  (h : CompatibleCompleteGroupNorm L) {α : CountableOrdinal} {γ : Ordinal}

noncomputable def lengthStagePolishSubgroup : PolishSubgroup (s.Ambient α G) := by
  have hg := @SeminormedCommGroup.toIsTopologicalGroup G
    (lengthNormedGroup G L h).toSeminormedCommGroup
  have hp := lengthNormedGroup_polish G L h
  let K := @exactStagePolishSubgroup s G (lengthNormedGroup G L h).toCommGroup
    (lengthNormedGroup G L h).toMetricSpace hg (lengthNormedGroup_complete G L h)
    hp.toSecondCountableTopology α γ
  exact PolishSubgroup.transportAmbientTopology (s.lengthAmbientTopology_eq L h (α := α)) K

noncomputable def lengthBeforePolishSubgroup {δ : CountableOrdinal} :
    PolishSubgroup (s.Ambient α G) := by
  have hg := @SeminormedCommGroup.toIsTopologicalGroup G
    (lengthNormedGroup G L h).toSeminormedCommGroup
  have hp := lengthNormedGroup_polish G L h
  let K := @exactBeforePolishSubgroup s G (lengthNormedGroup G L h).toCommGroup
    (lengthNormedGroup G L h).toMetricSpace hg (lengthNormedGroup_complete G L h)
    hp.toSecondCountableTopology α δ
  exact PolishSubgroup.transportAmbientTopology (s.lengthAmbientTopology_eq L h (α := α)) K

theorem lengthStagePolishSubgroup_carrier :
    ((s.lengthStagePolishSubgroup L h (α := α) (γ := γ)).subgroup : Set (s.Ambient α G)) =
      s.stageCarrier γ := by
  have hg := @SeminormedCommGroup.toIsTopologicalGroup G
    (lengthNormedGroup G L h).toSeminormedCommGroup
  have hp := lengthNormedGroup_polish G L h
  unfold lengthStagePolishSubgroup
  rw [PolishSubgroup.transportAmbientTopology_subgroup, exactStagePolishSubgroup_subgroup]
  change @stageCarrier _ G _
    (lengthNormedGroup G L h).toMetricSpace.toUniformSpace.toTopologicalSpace α γ = _
  rw [lengthNormedGroup_topology G L h]

theorem lengthBeforePolishSubgroup_carrier {δ : CountableOrdinal} :
    ((s.lengthBeforePolishSubgroup L h (α := α) (δ := δ)).subgroup :
      Set (s.Ambient α G)) = s.beforeCarrier δ.val := by
  have hg := @SeminormedCommGroup.toIsTopologicalGroup G
    (lengthNormedGroup G L h).toSeminormedCommGroup
  have hp := lengthNormedGroup_polish G L h
  unfold lengthBeforePolishSubgroup
  rw [PolishSubgroup.transportAmbientTopology_subgroup, exactBeforePolishSubgroup_subgroup]
  ext x
  refine (@mem_beforeSubgroup s G _
    (lengthNormedGroup G L h).toMetricSpace.toUniformSpace.toTopologicalSpace
    hg inferInstance α x δ.val).trans ?_
  change x ∈ @beforeCarrier _ G _
    (lengthNormedGroup G L h).toMetricSpace.toUniformSpace.toTopologicalSpace α δ.val ↔ _
  rw [lengthNormedGroup_topology G L h]

theorem lengthStagePolishSubgroup_hasCompatibleCompleteLeftInvariantMetric :
    @HasCompatibleCompleteLeftInvariantMetric
      (s.lengthStagePolishSubgroup L h (α := α) (γ := γ)).subgroup inferInstance
      (s.lengthStagePolishSubgroup L h (α := α) (γ := γ)).topology := by
  have hg := @SeminormedCommGroup.toIsTopologicalGroup G
    (lengthNormedGroup G L h).toSeminormedCommGroup
  have hp := lengthNormedGroup_polish G L h
  let : NormedCommGroup G := lengthNormedGroup G L h
  let : CompleteSpace G := lengthNormedGroup_complete G L h
  have hk := s.stageTopology_hasCompatibleCompleteLeftInvariantMetric
    (G := G) (α := α) (γ := γ)
  unfold lengthStagePolishSubgroup
  exact PolishSubgroup.transportAmbientTopology_hasCompatibleCompleteLeftInvariantMetric
    (s.lengthAmbientTopology_eq L h (α := α)) _ hk

theorem lengthBeforePolishSubgroup_hasCompatibleCompleteLeftInvariantMetric
    {δ : CountableOrdinal} :
    @HasCompatibleCompleteLeftInvariantMetric
      (s.lengthBeforePolishSubgroup L h (α := α) (δ := δ)).subgroup inferInstance
      (s.lengthBeforePolishSubgroup L h (α := α) (δ := δ)).topology := by
  have hg := @SeminormedCommGroup.toIsTopologicalGroup G
    (lengthNormedGroup G L h).toSeminormedCommGroup
  have hp := lengthNormedGroup_polish G L h
  let : NormedCommGroup G := lengthNormedGroup G L h
  let : CompleteSpace G := lengthNormedGroup_complete G L h
  have hk := s.beforeProjectiveTopology_hasCompatibleCompleteLeftInvariantMetric
    (G := G) (α := α) (γ := δ)
  unfold lengthBeforePolishSubgroup
  exact PolishSubgroup.transportAmbientTopology_hasCompatibleCompleteLeftInvariantMetric
    (s.lengthAmbientTopology_eq L h (α := α)) _ hk

theorem lengthStagePolishSubgroup_sourceTopology :
    HEq (s.lengthStagePolishSubgroup L h (α := α) (γ := γ)).topology
      (letI : NormedCommGroup G := lengthNormedGroup G L h
       letI : TopologicalSpace G :=
         (lengthNormedGroup G L h).toMetricSpace.toUniformSpace.toTopologicalSpace
       s.pseudolengthTopology L (α := α) (γ := γ)) := by
  have hg := @SeminormedCommGroup.toIsTopologicalGroup G
    (lengthNormedGroup G L h).toSeminormedCommGroup
  have hp := lengthNormedGroup_polish G L h
  let K := @exactStagePolishSubgroup s G (lengthNormedGroup G L h).toCommGroup
    (lengthNormedGroup G L h).toMetricSpace hg (lengthNormedGroup_complete G L h)
    hp.toSecondCountableTopology α γ
  have hr := @exactStagePolishSubgroup_pseudolengthTopology s G
    (lengthNormedGroup G L h).toCommGroup (lengthNormedGroup G L h).toMetricSpace
    hg (lengthNormedGroup_complete G L h) hp.toSecondCountableTopology α γ L
    (lengthNormedGroup_dist G L h)
  unfold lengthStagePolishSubgroup
  exact (PolishSubgroup.transportAmbientTopology_topology_heq
    (s.lengthAmbientTopology_eq L h (α := α)) K).trans (heq_of_eq hr)

theorem lengthBeforePolishSubgroup_sourceTopology {δ : CountableOrdinal} :
    HEq (s.lengthBeforePolishSubgroup L h (α := α) (δ := δ)).topology
      (letI : NormedCommGroup G := lengthNormedGroup G L h
       letI : TopologicalSpace G :=
         (lengthNormedGroup G L h).toMetricSpace.toUniformSpace.toTopologicalSpace
       s.beforePseudolengthTopology L (α := α) (γ := δ)) := by
  have hg := @SeminormedCommGroup.toIsTopologicalGroup G
    (lengthNormedGroup G L h).toSeminormedCommGroup
  have hp := lengthNormedGroup_polish G L h
  let K := @exactBeforePolishSubgroup s G (lengthNormedGroup G L h).toCommGroup
    (lengthNormedGroup G L h).toMetricSpace hg (lengthNormedGroup_complete G L h)
    hp.toSecondCountableTopology α δ
  have hr := @exactBeforePolishSubgroup_pseudolengthTopology s G
    (lengthNormedGroup G L h).toCommGroup (lengthNormedGroup G L h).toMetricSpace
    hg (lengthNormedGroup_complete G L h) hp.toSecondCountableTopology α δ L
    (lengthNormedGroup_dist G L h)
  unfold lengthBeforePolishSubgroup
  exact (PolishSubgroup.transportAmbientTopology_topology_heq
    (s.lengthAmbientTopology_eq L h (α := α)) K).trans (heq_of_eq hr)

end SequenceGroups.CofinalSystem
end Papers.ComplexityPolishSubgroups20261115
