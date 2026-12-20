module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceLengthStagePolish

/-!
# Source topologies on the original fixed-length S/D range subgroups

The right side is independently generated from strict-rank q_u coordinates and
translated root norm balls, transported by the actual inverse range equivalence.
HEq explicitly retains the original ambient carrier/topology presentation change.
The row norms are precisely the fixed-L sum and fixed-L variation already proved;
no equality with an independently selected Multiplicative topology is asserted.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem

open Topology TopologicalSpace

variable (s : CofinalSystem) {G : Type*} [CommGroup G] [t : TopologicalSpace G]
  [IsTopologicalGroup G] [PolishSpace G] (L : GroupNorm G)
  (h : CompatibleCompleteGroupNorm L) {α : CountableOrdinal} (hα : α.val ≠ 0)

theorem lengthSummableRootPolishSubgroup_sourceTopology :
    HEq (s.lengthSummableRootPolishSubgroup L h hα).topology
      (letI : NormedCommGroup G := lengthNormedGroup G L h
       letI : CompleteSpace G := lengthNormedGroup_complete G L h
       induced (MonoidHom.ofInjective
         (f := s.rootGraphProjection (E := L1Rows G) hα (l1RowHom G))
         (s.rootGraphProjection_injective hα (l1RowHom G) (l1RowHom_injective G))).symm
         (s.rootGraphSourceTopology (E := L1Rows G) hα (l1RowHom G) L)) := by
  have hg := @SeminormedCommGroup.toIsTopologicalGroup G
    (lengthNormedGroup G L h).toSeminormedCommGroup
  have hp := lengthNormedGroup_polish G L h
  have hs := lengthNormedGroup_separable G L h
  let : NormedCommGroup G := lengthNormedGroup G L h
  let : CompleteSpace G := lengthNormedGroup_complete G L h
  have hr := s.rootGraphPolishSubgroup_topology_eq_full_source hα (l1RowHom G)
    (fun n ↦ (l1Row_lipschitz_eval G n).continuous) (l1RowHom_injective G) L
    (lengthNormedGroup_dist G L h)
  rw [s.rootGraphFullSourceTopology_eq_strict_source hα (l1RowHom G) L
    (lengthNormedGroup_dist G L h) (continuous_l1UniformRow G)] at hr
  unfold lengthSummableRootPolishSubgroup
  exact (PolishSubgroup.transportAmbientTopology_topology_heq
    (s.lengthAmbientTopology_eq L h (α := α))
    (s.summableRootPolishSubgroup (G := G) hα)).trans (heq_of_eq hr)

theorem lengthVariationRootPolishSubgroup_sourceTopology :
    HEq (s.lengthVariationRootPolishSubgroup L h hα).topology
      (letI : NormedCommGroup G := lengthNormedGroup G L h
       letI : CompleteSpace G := lengthNormedGroup_complete G L h
       induced (MonoidHom.ofInjective
         (f := s.rootGraphProjection (E := BVRows G) hα (bvRowHom G))
         (s.rootGraphProjection_injective hα (bvRowHom G) (bvRowHom_injective G))).symm
         (s.rootGraphSourceTopology (E := BVRows G) hα (bvRowHom G) L)) := by
  have hg := @SeminormedCommGroup.toIsTopologicalGroup G
    (lengthNormedGroup G L h).toSeminormedCommGroup
  have hp := lengthNormedGroup_polish G L h
  have hs := lengthNormedGroup_separable G L h
  let : NormedCommGroup G := lengthNormedGroup G L h
  let : CompleteSpace G := lengthNormedGroup_complete G L h
  have hr := s.rootGraphPolishSubgroup_topology_eq_full_source hα (bvRowHom G)
    (continuous_bvRowHom_coordinate G) (bvRowHom_injective G) L
    (lengthNormedGroup_dist G L h)
  rw [s.rootGraphFullSourceTopology_eq_strict_source hα (bvRowHom G) L
    (lengthNormedGroup_dist G L h) (continuous_bvUniformRow G)] at hr
  unfold lengthVariationRootPolishSubgroup
  exact (PolishSubgroup.transportAmbientTopology_topology_heq
    (s.lengthAmbientTopology_eq L h (α := α))
    (s.variationRootPolishSubgroup (G := G) hα)).trans (heq_of_eq hr)

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem
