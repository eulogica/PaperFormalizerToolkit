module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceInvariantMetric
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceStageTopology

/-!
# Complete invariant metrics on the actual closed stage model

The countable encodings are chosen from the already proved countability of the
actual leaf and active-node types. Weighted product metrics retain the original
product uniformity, and the closed compatibility subgroup inherits that same
uniformity. No CLI conclusion is an assumed structure field or parameter.
Transport to the original leaf stage and projective-before models is separate.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem

open Set Topology
open scoped OnePoint

variable (s : CofinalSystem) {G : Type*} [NormedCommGroup G]
  {α : CountableOrdinal} {γ : Ordinal}

@[instance_reducible]
noncomputable def leafInvariantMetric : MetricSpace (s.Ambient α G) := by
  letI : Encodable (s.Leaf α) := Encodable.ofCountable _
  exact invariantPiMetric (fun _ : s.Leaf α ↦ G)

theorem leafInvariantMetric_uniformity :
    (s.leafInvariantMetric (G := G) (α := α)).toUniformSpace =
      (inferInstance : UniformSpace (s.Ambient α G)) := rfl

@[instance_reducible]
noncomputable def activeRowsInvariantMetric :
    MetricSpace (s.ActiveNode α γ → C(OnePoint ℕ, G)) := by
  letI : Encodable (s.ActiveNode α γ) := Encodable.ofCountable _
  exact invariantPiMetric (fun _ : s.ActiveNode α γ ↦ C(OnePoint ℕ, G))

theorem activeRowsInvariantMetric_uniformity :
    (s.activeRowsInvariantMetric (G := G) (α := α) (γ := γ)).toUniformSpace =
      (inferInstance : UniformSpace (s.ActiveNode α γ → C(OnePoint ℕ, G))) := rfl

@[instance_reducible]
noncomputable def rowModelInvariantMetric : MetricSpace (s.RowModel α γ G) := by
  letI : MetricSpace (s.Ambient α G) := s.leafInvariantMetric
  letI : MetricSpace (s.ActiveNode α γ → C(OnePoint ℕ, G)) := s.activeRowsInvariantMetric
  exact inferInstance

theorem rowModelInvariantMetric_uniformity :
    (s.rowModelInvariantMetric (G := G) (α := α) (γ := γ)).toUniformSpace =
      (inferInstance : UniformSpace (s.RowModel α γ G)) := rfl

theorem rowModelInvariantMetric_complete [CompleteSpace G] :
    @CompleteSpace (s.RowModel α γ G) s.rowModelInvariantMetric.toUniformSpace := by
  rw [s.rowModelInvariantMetric_uniformity]
  infer_instance

theorem rowModelInvariantMetric_mul_left_isometry (c : s.RowModel α γ G) :
    letI : MetricSpace (s.RowModel α γ G) := s.rowModelInvariantMetric
    Isometry (fun z : s.RowModel α γ G ↦ c * z) := by
  let : Encodable (s.Leaf α) := Encodable.ofCountable _
  let : Encodable (s.ActiveNode α γ) := Encodable.ofCountable _
  let : MetricSpace (s.Ambient α G) := s.leafInvariantMetric
  let : MetricSpace (s.ActiveNode α γ → C(OnePoint ℕ, G)) := s.activeRowsInvariantMetric
  have : IsIsometricSMul C(OnePoint ℕ, G) C(OnePoint ℕ, G) :=
    ⟨fun c ↦ convergentRow_mul_left_isometry c⟩
  have : IsIsometricSMul (s.Ambient α G) (s.Ambient α G) :=
    ⟨fun c ↦ invariantPiMetric_mul_left_isometry (fun _ : s.Leaf α ↦ G) c⟩
  have : IsIsometricSMul (s.ActiveNode α γ → C(OnePoint ℕ, G))
      (s.ActiveNode α γ → C(OnePoint ℕ, G)) :=
    ⟨fun c ↦ invariantPiMetric_mul_left_isometry
      (fun _ : s.ActiveNode α γ ↦ C(OnePoint ℕ, G)) c⟩
  exact isometry_smul (s.RowModel α γ G) c

@[instance_reducible]
noncomputable def compatibleInvariantMetric :
    MetricSpace (s.compatibleSubgroup (G := G) (α := α) (γ := γ)) := by
  letI : MetricSpace (s.RowModel α γ G) := s.rowModelInvariantMetric
  exact MetricSpace.induced Subtype.val Subtype.val_injective s.rowModelInvariantMetric

theorem compatibleInvariantMetric_uniformity :
    (s.compatibleInvariantMetric (G := G) (α := α) (γ := γ)).toUniformSpace =
      (inferInstance : UniformSpace (s.compatibleSubgroup (G := G) (α := α) (γ := γ))) := rfl

theorem compatibleInvariantMetric_complete [CompleteSpace G] :
    @CompleteSpace (s.compatibleSubgroup (G := G) (α := α) (γ := γ))
      s.compatibleInvariantMetric.toUniformSpace := by
  rw [s.compatibleInvariantMetric_uniformity]
  exact (s.isClosed_compatible (G := G) (α := α) (γ := γ)).completeSpace_coe

theorem compatibleInvariantMetric_mul_left_isometry
    (c : s.compatibleSubgroup (G := G) (α := α) (γ := γ)) :
    letI : MetricSpace (s.compatibleSubgroup (G := G) (α := α) (γ := γ)) :=
      s.compatibleInvariantMetric
    Isometry (fun z : s.compatibleSubgroup (G := G) (α := α) (γ := γ) ↦ c * z) := by
  let : MetricSpace (s.RowModel α γ G) := s.rowModelInvariantMetric
  let : MetricSpace (s.compatibleSubgroup (G := G) (α := α) (γ := γ)) :=
    s.compatibleInvariantMetric
  apply isometry_iff_dist_eq.2
  intro x y
  change dist (c.val * x.val) (c.val * y.val) = dist x.val y.val
  exact (s.rowModelInvariantMetric_mul_left_isometry c.val).dist_eq x.val y.val

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem
