module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceStageCLI
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceRootLengthTopology

/-!
# Actual complete invariant metrics on the S/D root graph models

The product uses the proved closed-stage metric and the genuine row-model norm
metric. The literal root compatibility subgroup is closed by coordinate continuity.
Its complete invariant metric induces both independently defined source topologies.
The L1/BV instances discharge the row continuity premises with the checked maps.
Transport to the actual ambient range subgroup is a separate next construction.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem

open Topology TopologicalSpace

variable (s : CofinalSystem) {G E : Type*} [NormedCommGroup G] [NormedCommGroup E]
  {α : CountableOrdinal} (hα : α.val ≠ 0) (ρ : E →* (ℕ → G))

@[instance_reducible]
noncomputable def rootModelInvariantMetric :
    MetricSpace (s.RootGraphModel (G := G) (E := E) (α := α)) := by
  letI : MetricSpace (s.compatibleSubgroup (G := G) (α := α) (γ := α.val)) :=
    s.compatibleInvariantMetric
  exact inferInstance

theorem rootModelInvariantMetric_uniformity :
    (s.rootModelInvariantMetric (G := G) (E := E) (α := α)).toUniformSpace =
      (inferInstance : UniformSpace (s.RootGraphModel (G := G) (E := E) (α := α))) := rfl

theorem rootModelInvariantMetric_complete [CompleteSpace G] [CompleteSpace E] :
    @CompleteSpace (s.RootGraphModel (G := G) (E := E) (α := α))
      s.rootModelInvariantMetric.toUniformSpace := by
  rw [s.rootModelInvariantMetric_uniformity]
  have : CompleteSpace (s.compatibleSubgroup (G := G) (α := α) (γ := α.val)) :=
    s.compatibleInvariantMetric_complete
  infer_instance

theorem rootModelInvariantMetric_mul_left_isometry
    (c : s.RootGraphModel (G := G) (E := E) (α := α)) :
    letI : MetricSpace (s.RootGraphModel (G := G) (E := E) (α := α)) :=
      s.rootModelInvariantMetric
    Isometry (fun z : s.RootGraphModel (G := G) (E := E) (α := α) ↦ c * z) := by
  let : MetricSpace (s.compatibleSubgroup (G := G) (α := α) (γ := α.val)) :=
    s.compatibleInvariantMetric
  have : IsIsometricSMul (s.compatibleSubgroup (G := G) (α := α) (γ := α.val))
      (s.compatibleSubgroup (G := G) (α := α) (γ := α.val)) :=
    ⟨fun c ↦ s.compatibleInvariantMetric_mul_left_isometry c⟩
  exact isometry_smul (s.RootGraphModel (G := G) (E := E) (α := α)) c

@[instance_reducible]
noncomputable def rootCompatibleInvariantMetric : MetricSpace (s.rootGraphSubgroup hα ρ) :=
  MetricSpace.induced Subtype.val Subtype.val_injective s.rootModelInvariantMetric

theorem rootCompatibleInvariantMetric_uniformity :
    (s.rootCompatibleInvariantMetric hα ρ).toUniformSpace =
      (inferInstance : UniformSpace (s.rootGraphSubgroup hα ρ)) := rfl

theorem rootCompatibleInvariantMetric_complete [CompleteSpace G] [CompleteSpace E]
    (hρ : ∀ n : ℕ, Continuous (fun e : E ↦ ρ e n)) :
    @CompleteSpace (s.rootGraphSubgroup hα ρ)
      (s.rootCompatibleInvariantMetric hα ρ).toUniformSpace := by
  rw [s.rootCompatibleInvariantMetric_uniformity]
  exact (s.isClosed_rootGraphCompatible hα ρ hρ).completeSpace_coe

theorem rootCompatibleInvariantMetric_mul_left_isometry (c : s.rootGraphSubgroup hα ρ) :
    letI : MetricSpace (s.rootGraphSubgroup hα ρ) := s.rootCompatibleInvariantMetric hα ρ
    Isometry (fun z : s.rootGraphSubgroup hα ρ ↦ c * z) := by
  let : MetricSpace (s.RootGraphModel (G := G) (E := E) (α := α)) :=
    s.rootModelInvariantMetric
  let : MetricSpace (s.rootGraphSubgroup hα ρ) := s.rootCompatibleInvariantMetric hα ρ
  apply isometry_iff_dist_eq.2
  intro x y
  change dist (c.val * x.val) (c.val * y.val) = dist x.val y.val
  exact (s.rootModelInvariantMetric_mul_left_isometry c.val).dist_eq x.val y.val

theorem rootGraph_hasCompatibleCompleteLeftInvariantMetric
    [CompleteSpace G] [CompleteSpace E]
    (hρ : ∀ n : ℕ, Continuous (fun e : E ↦ ρ e n)) :
    HasCompatibleCompleteLeftInvariantMetric (s.rootGraphSubgroup hα ρ) := by
  refine ⟨s.rootCompatibleInvariantMetric hα ρ, ?_,
    s.rootCompatibleInvariantMetric_complete hα ρ hρ, ?_⟩
  · rw [s.rootCompatibleInvariantMetric_uniformity]
    rfl
  · exact s.rootCompatibleInvariantMetric_mul_left_isometry hα ρ

theorem rootGraphFullSource_hasCompatibleCompleteLeftInvariantMetric
    [CompleteSpace G] [CompleteSpace E]
    (hρ : ∀ n : ℕ, Continuous (fun e : E ↦ ρ e n))
    (L : GroupNorm G) (hL : ∀ x y : G, dist x y = L (x⁻¹ * y)) :
    @HasCompatibleCompleteLeftInvariantMetric (s.rootGraphSubgroup hα ρ) inferInstance
      (s.rootGraphFullSourceTopology hα ρ L) := by
  rw [s.rootGraphFullSourceTopology_eq_graph hα ρ L hL]
  exact s.rootGraph_hasCompatibleCompleteLeftInvariantMetric hα ρ hρ

theorem rootGraphStrictSource_hasCompatibleCompleteLeftInvariantMetric
    [CompleteSpace G] [CompleteSpace E]
    (hρ : ∀ n : ℕ, Continuous (fun e : E ↦ ρ e n))
    (hρu : Continuous (fun e : E ↦ UniformFun.ofFun (ρ e)))
    (L : GroupNorm G) (hL : ∀ x y : G, dist x y = L (x⁻¹ * y)) :
    @HasCompatibleCompleteLeftInvariantMetric (s.rootGraphSubgroup hα ρ) inferInstance
      (s.rootGraphSourceTopology hα ρ L) := by
  rw [s.rootGraphSourceTopology_eq_graph hα ρ L hL hρu]
  exact s.rootGraph_hasCompatibleCompleteLeftInvariantMetric hα ρ hρ

section Concrete

variable [CompleteSpace G]

theorem summableRootGraphFullSource_hasCompatibleCompleteLeftInvariantMetric
    (L : GroupNorm G) (hL : ∀ x y : G, dist x y = L (x⁻¹ * y)) :
    @HasCompatibleCompleteLeftInvariantMetric (s.rootGraphSubgroup hα (l1RowHom G))
      inferInstance (s.rootGraphFullSourceTopology hα (l1RowHom G) L) :=
  s.rootGraphFullSource_hasCompatibleCompleteLeftInvariantMetric hα (l1RowHom G)
    (fun n ↦ (l1Row_lipschitz_eval G n).continuous) L hL

theorem variationRootGraphFullSource_hasCompatibleCompleteLeftInvariantMetric
    (L : GroupNorm G) (hL : ∀ x y : G, dist x y = L (x⁻¹ * y)) :
    @HasCompatibleCompleteLeftInvariantMetric (s.rootGraphSubgroup hα (bvRowHom G))
      inferInstance (s.rootGraphFullSourceTopology hα (bvRowHom G) L) :=
  s.rootGraphFullSource_hasCompatibleCompleteLeftInvariantMetric hα (bvRowHom G)
    (continuous_bvRowHom_coordinate G) L hL

theorem summableRootGraphStrictSource_hasCompatibleCompleteLeftInvariantMetric
    (L : GroupNorm G) (hL : ∀ x y : G, dist x y = L (x⁻¹ * y)) :
    @HasCompatibleCompleteLeftInvariantMetric (s.rootGraphSubgroup hα (l1RowHom G))
      inferInstance (s.rootGraphSourceTopology hα (l1RowHom G) L) :=
  s.rootGraphStrictSource_hasCompatibleCompleteLeftInvariantMetric hα (l1RowHom G)
    (fun n ↦ (l1Row_lipschitz_eval G n).continuous) (continuous_l1UniformRow G) L hL

theorem variationRootGraphStrictSource_hasCompatibleCompleteLeftInvariantMetric
    (L : GroupNorm G) (hL : ∀ x y : G, dist x y = L (x⁻¹ * y)) :
    @HasCompatibleCompleteLeftInvariantMetric (s.rootGraphSubgroup hα (bvRowHom G))
      inferInstance (s.rootGraphSourceTopology hα (bvRowHom G) L) :=
  s.rootGraphStrictSource_hasCompatibleCompleteLeftInvariantMetric hα (bvRowHom G)
    (continuous_bvRowHom_coordinate G) (continuous_bvUniformRow G) L hL

end Concrete
end Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem
