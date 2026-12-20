module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceStageInvariantMetric
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequencePseudolengthTopology

/-!
# Actual complete invariant metrics transported to the literal stages

The metric is pulled back from the genuine closed compatibility subgroup through
its actual group reconstruction equivalence. Its topology is proved equal to the
stage topology, and hence to the independently generated source q_u topology.
The CLI predicate below is ordinary existence of actual metric data; each part
of its witness is proved from the preceding constructions.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups

open Topology TopologicalSpace

/-- Existence of a compatible complete metric with isometric left translations. -/
def HasCompatibleCompleteLeftInvariantMetric (H : Type*) [Group H]
    [t : TopologicalSpace H] : Prop :=
  ∃ m : MetricSpace H,
    m.toUniformSpace.toTopologicalSpace = t ∧ @CompleteSpace H m.toUniformSpace ∧
      (letI : MetricSpace H := m
       ∀ c : H, Isometry (fun x : H ↦ c * x))

namespace CofinalSystem

variable (s : CofinalSystem) {G : Type*} [NormedCommGroup G]
  {α : CountableOrdinal} {γ : Ordinal}

noncomputable def stageCompatibleMulEquiv :
    s.stageSubgroup (G := G) (α := α) γ ≃*
      s.compatibleSubgroup (G := G) (α := α) (γ := γ) := by
  letI : TopologicalSpace (s.stageSubgroup (G := G) (α := α) γ) := s.stageTopology γ
  exact
    { toEquiv := s.stageRowHomeomorph.toEquiv
      map_mul' x y := (s.stageToCompatibleHom (G := G) (α := α) (γ := γ)).map_mul x y }

@[instance_reducible]
noncomputable def stageInvariantMetric :
    MetricSpace (s.stageSubgroup (G := G) (α := α) γ) :=
  MetricSpace.induced s.stageCompatibleMulEquiv s.stageCompatibleMulEquiv.injective
    s.compatibleInvariantMetric

theorem stageInvariantMetric_topology :
    (s.stageInvariantMetric (G := G) (α := α) (γ := γ)).toUniformSpace.toTopologicalSpace =
      s.stageTopology γ := by
  change induced (s.stageCompatibleMulEquiv (G := G) (α := α) (γ := γ))
    (s.compatibleInvariantMetric (G := G) (α := α) (γ := γ)).toUniformSpace.toTopologicalSpace =
      s.stageTopology γ
  rw [s.compatibleInvariantMetric_uniformity]
  let : TopologicalSpace (s.stageSubgroup (G := G) (α := α) γ) := s.stageTopology γ
  exact s.stageRowHomeomorph.isInducing.eq_induced.symm

theorem stageCompatibleMulEquiv_isometry :
    letI : MetricSpace (s.compatibleSubgroup (G := G) (α := α) (γ := γ)) :=
      s.compatibleInvariantMetric
    letI : MetricSpace (s.stageSubgroup (G := G) (α := α) γ) := s.stageInvariantMetric
    Isometry (s.stageCompatibleMulEquiv (G := G) (α := α) (γ := γ)) := by
  intro x y
  rfl

theorem stageInvariantMetric_complete [CompleteSpace G] :
    @CompleteSpace (s.stageSubgroup (G := G) (α := α) γ)
      s.stageInvariantMetric.toUniformSpace := by
  let : MetricSpace (s.compatibleSubgroup (G := G) (α := α) (γ := γ)) :=
    s.compatibleInvariantMetric
  let : MetricSpace (s.stageSubgroup (G := G) (α := α) γ) := s.stageInvariantMetric
  let : UniformSpace (s.stageSubgroup (G := G) (α := α) γ) :=
    s.stageInvariantMetric.toUniformSpace
  let : UniformSpace (s.compatibleSubgroup (G := G) (α := α) (γ := γ)) :=
    s.compatibleInvariantMetric.toUniformSpace
  have hi := s.stageCompatibleMulEquiv_isometry (G := G) (α := α) (γ := γ)
  exact (hi.isUniformInducing.completeSpace_congr s.stageCompatibleMulEquiv.surjective).2
    s.compatibleInvariantMetric_complete

theorem stageInvariantMetric_mul_left_isometry
    (c : s.stageSubgroup (G := G) (α := α) γ) :
    letI : MetricSpace (s.stageSubgroup (G := G) (α := α) γ) := s.stageInvariantMetric
    Isometry (fun x : s.stageSubgroup (G := G) (α := α) γ ↦ c * x) := by
  let : MetricSpace (s.compatibleSubgroup (G := G) (α := α) (γ := γ)) :=
    s.compatibleInvariantMetric
  let : MetricSpace (s.stageSubgroup (G := G) (α := α) γ) := s.stageInvariantMetric
  apply isometry_iff_dist_eq.2
  intro x y
  change dist (s.stageCompatibleMulEquiv (c * x)) (s.stageCompatibleMulEquiv (c * y)) =
    dist (s.stageCompatibleMulEquiv x) (s.stageCompatibleMulEquiv y)
  rw [map_mul, map_mul]
  exact (s.compatibleInvariantMetric_mul_left_isometry (s.stageCompatibleMulEquiv c)).dist_eq
    (s.stageCompatibleMulEquiv x) (s.stageCompatibleMulEquiv y)

theorem stageTopology_hasCompatibleCompleteLeftInvariantMetric [CompleteSpace G] :
    @HasCompatibleCompleteLeftInvariantMetric
      (s.stageSubgroup (G := G) (α := α) γ) inferInstance (s.stageTopology γ) := by
  refine ⟨s.stageInvariantMetric, s.stageInvariantMetric_topology,
    s.stageInvariantMetric_complete, ?_⟩
  exact s.stageInvariantMetric_mul_left_isometry

theorem pseudolengthTopology_hasCompatibleCompleteLeftInvariantMetric [CompleteSpace G]
    (L : GroupNorm G) (hL : ∀ x y : G, dist x y = L (x⁻¹ * y)) :
    @HasCompatibleCompleteLeftInvariantMetric
      (s.stageSubgroup (G := G) (α := α) γ) inferInstance (s.pseudolengthTopology L) := by
  rw [s.pseudolengthTopology_eq_stageTopology L hL]
  exact s.stageTopology_hasCompatibleCompleteLeftInvariantMetric

end CofinalSystem
end Papers.ComplexityPolishSubgroups20261115.SequenceGroups
