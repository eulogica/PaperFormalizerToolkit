module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceRootPolish

/-!
# Concrete root graph subgroups for the original fixed length

Ambient topology transport preserves the actual subgroup and intrinsic topology.
The source realization uses precisely its fixed length metric and GroupNorm=L.
No vector-space or bounded-length premise is introduced.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Topology TopologicalSpace

namespace PolishSubgroup

variable {A : Type*} [Group A] {t u : TopologicalSpace A}
  [htg : @IsTopologicalGroup A t inferInstance] [htp : @PolishSpace A t]
  [hug : @IsTopologicalGroup A u inferInstance] [hup : @PolishSpace A u]

/-- Change only the ambient topology's presentation along literal equality. -/
noncomputable def transportAmbientTopology (e : u = t)
    (K : @PolishSubgroup A _ u hug hup) : @PolishSubgroup A _ t htg htp := by
  cases e
  exact K

theorem transportAmbientTopology_subgroup (e : u = t)
    (K : @PolishSubgroup A _ u hug hup) :
    @PolishSubgroup.subgroup A _ t htg htp (transportAmbientTopology e K) =
      @PolishSubgroup.subgroup A _ u hug hup K := by
  cases e
  rfl

end PolishSubgroup

namespace SequenceGroups

variable (G : Type*) [CommGroup G] [t : TopologicalSpace G] [IsTopologicalGroup G]
  [PolishSpace G] (L : GroupNorm G) (h : CompatibleCompleteGroupNorm L)

omit [IsTopologicalGroup G] in
theorem lengthNormedGroup_separable :
    @SeparableSpace G (lengthNormedGroup G L h).toMetricSpace.toUniformSpace.toTopologicalSpace :=
  @SecondCountableTopology.to_separableSpace G
    (lengthNormedGroup G L h).toMetricSpace.toUniformSpace.toTopologicalSpace
    (lengthNormedGroup_polish G L h).toSecondCountableTopology

namespace CofinalSystem

variable (s : CofinalSystem) {G} {α : CountableOrdinal} (hα : α.val ≠ 0)

omit [IsTopologicalGroup G] [PolishSpace G] in
theorem lengthAmbientTopology_eq :
    @Pi.topologicalSpace (s.Leaf α) (fun _ ↦ G)
      (fun _ ↦ (lengthNormedGroup G L h).toMetricSpace.toUniformSpace.toTopologicalSpace) =
      @Pi.topologicalSpace (s.Leaf α) (fun _ ↦ G) (fun _ ↦ t) := by
  rw [lengthNormedGroup_topology G L h]

noncomputable def lengthSummableRootPolishSubgroup : PolishSubgroup (s.Ambient α G) := by
  have hg := @SeminormedCommGroup.toIsTopologicalGroup G
    (lengthNormedGroup G L h).toSeminormedCommGroup
  have hp := lengthNormedGroup_polish G L h
  let K := @summableRootPolishSubgroup G (lengthNormedGroup G L h)
    (lengthNormedGroup_complete G L h) s α hα (lengthNormedGroup_separable G L h)
  exact PolishSubgroup.transportAmbientTopology (s.lengthAmbientTopology_eq L h (α := α)) K

noncomputable def lengthVariationRootPolishSubgroup : PolishSubgroup (s.Ambient α G) := by
  have hg := @SeminormedCommGroup.toIsTopologicalGroup G
    (lengthNormedGroup G L h).toSeminormedCommGroup
  have hp := lengthNormedGroup_polish G L h
  let K := @variationRootPolishSubgroup G (lengthNormedGroup G L h)
    (lengthNormedGroup_complete G L h) s α hα (lengthNormedGroup_separable G L h)
  exact PolishSubgroup.transportAmbientTopology (s.lengthAmbientTopology_eq L h (α := α)) K

theorem lengthSummableRootPolishSubgroup_carrier :
    ((s.lengthSummableRootPolishSubgroup L h hα).subgroup : Set (s.Ambient α G)) =
      s.summableCarrier (extendedLength L) hα := by
  have hg := @SeminormedCommGroup.toIsTopologicalGroup G
    (lengthNormedGroup G L h).toSeminormedCommGroup
  have hp := lengthNormedGroup_polish G L h
  have hk := @summableRootPolishSubgroup_carrier G (lengthNormedGroup G L h)
    (lengthNormedGroup_complete G L h) s α hα (lengthNormedGroup_separable G L h)
  unfold lengthSummableRootPolishSubgroup
  rw [PolishSubgroup.transportAmbientTopology_subgroup]
  rw [hk]
  change @summableCarrier _ G _
    (lengthNormedGroup G L h).toMetricSpace.toUniformSpace.toTopologicalSpace α
    (extendedLength (@normGroupNorm G (lengthNormedGroup G L h).toNormedGroup)) hα = _
  rw [lengthNormedGroup_topology G L h, lengthNormedGroup_groupNorm G L h]

theorem lengthVariationRootPolishSubgroup_carrier :
    ((s.lengthVariationRootPolishSubgroup L h hα).subgroup : Set (s.Ambient α G)) =
      s.variationCarrier (extendedLength L) hα := by
  have hg := @SeminormedCommGroup.toIsTopologicalGroup G
    (lengthNormedGroup G L h).toSeminormedCommGroup
  have hp := lengthNormedGroup_polish G L h
  have hk := @variationRootPolishSubgroup_carrier G (lengthNormedGroup G L h)
    (lengthNormedGroup_complete G L h) s α hα (lengthNormedGroup_separable G L h)
  unfold lengthVariationRootPolishSubgroup
  rw [PolishSubgroup.transportAmbientTopology_subgroup]
  rw [hk]
  change @variationCarrier _ G _
    (lengthNormedGroup G L h).toMetricSpace.toUniformSpace.toTopologicalSpace α
    (extendedLength (@normGroupNorm G (lengthNormedGroup G L h).toNormedGroup)) hα = _
  rw [lengthNormedGroup_topology G L h, lengthNormedGroup_groupNorm G L h]

end CofinalSystem
end SequenceGroups
end Papers.ComplexityPolishSubgroups20261115
