module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceBeforeInvariantMetric
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceStageCLI
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceBeforePseudolengthTopology

/-!
# Actual complete invariant metrics on the literal projective-before groups

Pull the genuine closed common-leaf compatibility metric through the actual
before reconstruction group equivalence. Its topology is the exact projective
and independently generated strict q_u topology, not the ambient subspace one.
The metric witness, completeness and translation invariance are constructed.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups

open Topology TopologicalSpace

namespace CofinalSystem

variable (s : CofinalSystem) {G : Type*} [NormedCommGroup G]
  {α γ : CountableOrdinal}

noncomputable def beforeCompatibleMulEquiv :
    s.beforeSubgroup (G := G) (α := α) γ.val ≃*
      s.beforeProjectiveGroup (G := G) (α := α) (γ := γ) := by
  letI : TopologicalSpace (s.beforeSubgroup (G := G) (α := α) γ.val) := s.beforeProjectiveTopology
  exact
    { toEquiv := s.beforeProjectiveHomeomorph.toEquiv
      map_mul' x y := (s.beforeToProjectiveHom (G := G) (α := α) (γ := γ)).map_mul x y }

@[instance_reducible]
noncomputable def beforeInvariantMetric :
    MetricSpace (s.beforeSubgroup (G := G) (α := α) γ.val) :=
  MetricSpace.induced s.beforeCompatibleMulEquiv s.beforeCompatibleMulEquiv.injective
    s.beforeCompatibleInvariantMetric

theorem beforeInvariantMetric_topology :
    (s.beforeInvariantMetric (G := G) (α := α) (γ := γ)).toUniformSpace.toTopologicalSpace =
      s.beforeProjectiveTopology := by
  change induced (s.beforeCompatibleMulEquiv (G := G) (α := α) (γ := γ))
    (s.beforeCompatibleInvariantMetric (G := G)
      (α := α) (γ := γ)).toUniformSpace.toTopologicalSpace =
      s.beforeProjectiveTopology
  rw [s.beforeCompatibleInvariantMetric_uniformity]
  let : TopologicalSpace (s.beforeSubgroup (G := G) (α := α) γ.val) := s.beforeProjectiveTopology
  exact s.beforeProjectiveHomeomorph.isInducing.eq_induced.symm

theorem beforeCompatibleMulEquiv_isometry :
    letI : MetricSpace (s.beforeProjectiveGroup (G := G) (α := α) (γ := γ)) :=
      s.beforeCompatibleInvariantMetric
    letI : MetricSpace (s.beforeSubgroup (G := G) (α := α) γ.val) := s.beforeInvariantMetric
    Isometry (s.beforeCompatibleMulEquiv (G := G) (α := α) (γ := γ)) := by
  intro x y
  rfl

theorem beforeInvariantMetric_complete [CompleteSpace G] :
    @CompleteSpace (s.beforeSubgroup (G := G) (α := α) γ.val)
      s.beforeInvariantMetric.toUniformSpace := by
  let : MetricSpace (s.beforeProjectiveGroup (G := G) (α := α) (γ := γ)) :=
    s.beforeCompatibleInvariantMetric
  let : MetricSpace (s.beforeSubgroup (G := G) (α := α) γ.val) := s.beforeInvariantMetric
  let : UniformSpace (s.beforeSubgroup (G := G) (α := α) γ.val) :=
    s.beforeInvariantMetric.toUniformSpace
  let : UniformSpace (s.beforeProjectiveGroup (G := G) (α := α) (γ := γ)) :=
    s.beforeCompatibleInvariantMetric.toUniformSpace
  have hi := s.beforeCompatibleMulEquiv_isometry (G := G) (α := α) (γ := γ)
  exact (hi.isUniformInducing.completeSpace_congr s.beforeCompatibleMulEquiv.surjective).2
    s.beforeCompatibleInvariantMetric_complete

theorem beforeInvariantMetric_mul_left_isometry
    (c : s.beforeSubgroup (G := G) (α := α) γ.val) :
    letI : MetricSpace (s.beforeSubgroup (G := G) (α := α) γ.val) := s.beforeInvariantMetric
    Isometry (fun x : s.beforeSubgroup (G := G) (α := α) γ.val ↦ c * x) := by
  let : MetricSpace (s.beforeProjectiveGroup (G := G) (α := α) (γ := γ)) :=
    s.beforeCompatibleInvariantMetric
  let : MetricSpace (s.beforeSubgroup (G := G) (α := α) γ.val) := s.beforeInvariantMetric
  apply isometry_iff_dist_eq.2
  intro x y
  change dist (s.beforeCompatibleMulEquiv (c * x)) (s.beforeCompatibleMulEquiv (c * y)) =
    dist (s.beforeCompatibleMulEquiv x) (s.beforeCompatibleMulEquiv y)
  rw [map_mul, map_mul]
  exact (s.beforeCompatibleInvariantMetric_mul_left_isometry (s.beforeCompatibleMulEquiv c)).dist_eq
    (s.beforeCompatibleMulEquiv x) (s.beforeCompatibleMulEquiv y)

theorem beforeProjectiveTopology_hasCompatibleCompleteLeftInvariantMetric [CompleteSpace G] :
    @HasCompatibleCompleteLeftInvariantMetric
      (s.beforeSubgroup (G := G) (α := α) γ.val) inferInstance (s.beforeProjectiveTopology) := by
  refine ⟨s.beforeInvariantMetric, s.beforeInvariantMetric_topology,
    s.beforeInvariantMetric_complete, ?_⟩
  exact s.beforeInvariantMetric_mul_left_isometry

theorem beforePseudolengthTopology_hasCompatibleCompleteLeftInvariantMetric [CompleteSpace G]
    (L : GroupNorm G) (hL : ∀ x y : G, dist x y = L (x⁻¹ * y)) :
    @HasCompatibleCompleteLeftInvariantMetric
      (s.beforeSubgroup (G := G) (α := α) γ.val) inferInstance
      (s.beforePseudolengthTopology L) := by
  rw [s.beforePseudolengthTopology_eq_projective L hL]
  exact s.beforeProjectiveTopology_hasCompatibleCompleteLeftInvariantMetric

end CofinalSystem
end Papers.ComplexityPolishSubgroups20261115.SequenceGroups
