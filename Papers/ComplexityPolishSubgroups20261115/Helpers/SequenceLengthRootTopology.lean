module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceRootLengthTopology
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceLengthRootPolish

/-!
# Fixed-L specialization of the genuine root source topology

The normed realization is chosen from the actual compatible complete GroupNorm.
Its metric topology was already proved equal to the original topology. These
specializations use that very realization, not an arbitrary pre-existing norm.
The range-transport identity is in the preceding source-topology module; complete
invariant metrics for the full recursive models remain a separate obligation.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups

open Set Topology TopologicalSpace

section FixedMetric

variable (G : Type*) [CommGroup G] [t : TopologicalSpace G]
  (L : GroupNorm G) (h : CompatibleCompleteGroupNorm L)

theorem lengthNormedGroup_dist (x y : G) :
    @dist G (lengthNormedGroup G L h).toMetricSpace.toDist x y = L (x⁻¹ * y) :=
  h.choose_spec.2.1 x y

namespace CofinalSystem

variable (s : CofinalSystem) {G} {α : CountableOrdinal} (hα : α.val ≠ 0)

theorem lengthSummableRootGraphSourceTopology_eq_graph :
    letI : NormedCommGroup G := lengthNormedGroup G L h
    letI : CompleteSpace G := lengthNormedGroup_complete G L h
    letI : TopologicalSpace (L1Rows G) :=
      (inferInstance : NormedCommGroup (L1Rows G)).toMetricSpace.toUniformSpace.toTopologicalSpace
    s.rootGraphFullSourceTopology hα (l1RowHom G) L =
      (inferInstance : TopologicalSpace (s.rootGraphSubgroup hα (l1RowHom G))) := by
  let : NormedCommGroup G := lengthNormedGroup G L h
  let : CompleteSpace G := lengthNormedGroup_complete G L h
  let : TopologicalSpace (L1Rows G) :=
    (inferInstance : NormedCommGroup (L1Rows G)).toMetricSpace.toUniformSpace.toTopologicalSpace
  have hr := s.rootGraphFullSourceTopology_eq_graph hα (l1RowHom G) L
    (lengthNormedGroup_dist G L h)
  simpa only [inferInstance, instTopologicalSpaceSubtype, instTopologicalSpaceProd,
    s.lengthAmbientTopology_eq L h (α := α)] using hr

theorem lengthVariationRootGraphSourceTopology_eq_graph :
    letI : NormedCommGroup G := lengthNormedGroup G L h
    letI : CompleteSpace G := lengthNormedGroup_complete G L h
    s.rootGraphFullSourceTopology hα (bvRowHom G) L =
      (inferInstance : TopologicalSpace (s.rootGraphSubgroup hα (bvRowHom G))) := by
  let : NormedCommGroup G := lengthNormedGroup G L h
  let : CompleteSpace G := lengthNormedGroup_complete G L h
  have hr := s.rootGraphFullSourceTopology_eq_graph hα (bvRowHom G) L
    (lengthNormedGroup_dist G L h)
  simpa only [inferInstance, instTopologicalSpaceSubtype, instTopologicalSpaceProd,
    s.lengthAmbientTopology_eq L h (α := α)] using hr

theorem lengthSummableRootGraphStrictSourceTopology_eq_graph :
    letI : NormedCommGroup G := lengthNormedGroup G L h
    letI : CompleteSpace G := lengthNormedGroup_complete G L h
    letI : TopologicalSpace (L1Rows G) :=
      (inferInstance : NormedCommGroup (L1Rows G)).toMetricSpace.toUniformSpace.toTopologicalSpace
    s.rootGraphSourceTopology hα (l1RowHom G) L =
      (inferInstance : TopologicalSpace (s.rootGraphSubgroup hα (l1RowHom G))) := by
  let : NormedCommGroup G := lengthNormedGroup G L h
  let : CompleteSpace G := lengthNormedGroup_complete G L h
  let : TopologicalSpace (L1Rows G) :=
    (inferInstance : NormedCommGroup (L1Rows G)).toMetricSpace.toUniformSpace.toTopologicalSpace
  have hr := s.rootGraphSourceTopology_eq_graph hα (l1RowHom G) L
    (lengthNormedGroup_dist G L h) (continuous_l1UniformRow G)
  simpa only [inferInstance, instTopologicalSpaceSubtype, instTopologicalSpaceProd,
    s.lengthAmbientTopology_eq L h (α := α)] using hr

theorem lengthVariationRootGraphStrictSourceTopology_eq_graph :
    letI : NormedCommGroup G := lengthNormedGroup G L h
    letI : CompleteSpace G := lengthNormedGroup_complete G L h
    s.rootGraphSourceTopology hα (bvRowHom G) L =
      (inferInstance : TopologicalSpace (s.rootGraphSubgroup hα (bvRowHom G))) := by
  let : NormedCommGroup G := lengthNormedGroup G L h
  let : CompleteSpace G := lengthNormedGroup_complete G L h
  have hr := s.rootGraphSourceTopology_eq_graph hα (bvRowHom G) L
    (lengthNormedGroup_dist G L h) (continuous_bvUniformRow G)
  simpa only [inferInstance, instTopologicalSpaceSubtype, instTopologicalSpaceProd,
    s.lengthAmbientTopology_eq L h (α := α)] using hr

end CofinalSystem
end FixedMetric

namespace CofinalSystem

variable (s : CofinalSystem) {G : Type*} [NormedCommGroup G] {α : CountableOrdinal}
  (hα : α.val ≠ 0) (L : GroupNorm G) (hnorm : ∀ g : G, ‖g‖ = L g)

include hnorm

theorem summableRootGraph_norm_eq_fixedLength_sum
    (z : s.rootGraphSubgroup hα (l1RowHom G)) :
    ‖s.rootGraphRowProjection hα (l1RowHom G) z‖ =
      ∑' n : ℕ, L (s.rootRow (s.rootGraphProjection hα (l1RowHom G) z) hα n) := by
  rw [s.summableRootGraph_norm_eq_root_sum hα]
  simp only [hnorm]

theorem variationRootGraph_norm_eq_fixedLength_variation [CompleteSpace G]
    (z : s.rootGraphSubgroup hα (bvRowHom G)) :
    ‖s.rootGraphRowProjection hα (bvRowHom G) z‖ =
      ∑' n : ℕ, L (incrementHom (s.rootRow (s.rootGraphProjection hα (bvRowHom G) z) hα) n) := by
  rw [s.variationRootGraph_norm_eq_root_variation hα]
  simp only [hnorm]

end CofinalSystem
end Papers.ComplexityPolishSubgroups20261115.SequenceGroups
