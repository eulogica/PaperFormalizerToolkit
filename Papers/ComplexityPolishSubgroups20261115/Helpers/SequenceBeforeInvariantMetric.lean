module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceStageInvariantMetric
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceBeforeTopology

/-!
# Actual complete invariant metrics on the projective-before model

Use every ordinal below gamma, not a cofinal replacement. Its actual countability
supplies the encoding for the product of the already constructed closed stage
metrics. The literal common-leaf compatibility group is closed and inherits the
same complete invariant metric. Transport to the before/source topology is separate.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem

open Set Topology

variable (s : CofinalSystem) {G : Type*} [NormedCommGroup G]
  {α γ : CountableOrdinal}

@[instance_reducible]
noncomputable def lowerCoordinatesInvariantMetric :
    MetricSpace ((δ : LowerRank γ) →
      s.compatibleSubgroup (G := G) (α := α) (γ := δ.val)) := by
  letI : Encodable (LowerRank γ) := Encodable.ofCountable _
  letI : (δ : LowerRank γ) →
      MetricSpace (s.compatibleSubgroup (G := G) (α := α) (γ := δ.val)) :=
    fun _ ↦ s.compatibleInvariantMetric
  exact invariantPiMetric
    (fun δ : LowerRank γ ↦ s.compatibleSubgroup (G := G) (α := α) (γ := δ.val))

theorem lowerCoordinatesInvariantMetric_uniformity :
    (s.lowerCoordinatesInvariantMetric (G := G) (α := α) (γ := γ)).toUniformSpace =
      (inferInstance : UniformSpace ((δ : LowerRank γ) →
        s.compatibleSubgroup (G := G) (α := α) (γ := δ.val))) := rfl

theorem lowerCoordinatesInvariantMetric_mul_left_isometry
    (c : (δ : LowerRank γ) → s.compatibleSubgroup (G := G) (α := α) (γ := δ.val)) :
    letI : MetricSpace ((δ : LowerRank γ) →
        s.compatibleSubgroup (G := G) (α := α) (γ := δ.val)) := s.lowerCoordinatesInvariantMetric
    Isometry (fun z ↦ c * z) := by
  let : Encodable (LowerRank γ) := Encodable.ofCountable _
  let : (δ : LowerRank γ) →
      MetricSpace (s.compatibleSubgroup (G := G) (α := α) (γ := δ.val)) :=
    fun _ ↦ s.compatibleInvariantMetric
  have : (δ : LowerRank γ) →
      IsIsometricSMul (s.compatibleSubgroup (G := G) (α := α) (γ := δ.val))
        (s.compatibleSubgroup (G := G) (α := α) (γ := δ.val)) :=
    fun _ ↦ ⟨fun c ↦ s.compatibleInvariantMetric_mul_left_isometry c⟩
  exact invariantPiMetric_mul_left_isometry
    (fun δ : LowerRank γ ↦ s.compatibleSubgroup (G := G) (α := α) (γ := δ.val)) c

@[instance_reducible]
noncomputable def beforeModelInvariantMetric : MetricSpace (s.BeforeModel (G := G) α γ) := by
  letI : MetricSpace (s.Ambient α G) := s.leafInvariantMetric
  letI : MetricSpace ((δ : LowerRank γ) →
      s.compatibleSubgroup (G := G) (α := α) (γ := δ.val)) := s.lowerCoordinatesInvariantMetric
  exact inferInstance

theorem beforeModelInvariantMetric_uniformity :
    (s.beforeModelInvariantMetric (G := G) (α := α) (γ := γ)).toUniformSpace =
      (inferInstance : UniformSpace (s.BeforeModel (G := G) α γ)) := rfl

theorem beforeModelInvariantMetric_complete [CompleteSpace G] :
    @CompleteSpace (s.BeforeModel (G := G) α γ) s.beforeModelInvariantMetric.toUniformSpace := by
  rw [s.beforeModelInvariantMetric_uniformity]
  infer_instance

theorem beforeModelInvariantMetric_mul_left_isometry (c : s.BeforeModel (G := G) α γ) :
    letI : MetricSpace (s.BeforeModel (G := G) α γ) := s.beforeModelInvariantMetric
    Isometry (fun z : s.BeforeModel (G := G) α γ ↦ c * z) := by
  let : Encodable (s.Leaf α) := Encodable.ofCountable _
  let : MetricSpace (s.Ambient α G) := s.leafInvariantMetric
  let : MetricSpace ((δ : LowerRank γ) →
      s.compatibleSubgroup (G := G) (α := α) (γ := δ.val)) := s.lowerCoordinatesInvariantMetric
  have : IsIsometricSMul (s.Ambient α G) (s.Ambient α G) :=
    ⟨fun c ↦ invariantPiMetric_mul_left_isometry (fun _ : s.Leaf α ↦ G) c⟩
  have : IsIsometricSMul ((δ : LowerRank γ) →
      s.compatibleSubgroup (G := G) (α := α) (γ := δ.val))
      ((δ : LowerRank γ) → s.compatibleSubgroup (G := G) (α := α) (γ := δ.val)) :=
    ⟨fun c ↦ s.lowerCoordinatesInvariantMetric_mul_left_isometry c⟩
  exact isometry_smul (s.BeforeModel (G := G) α γ) c

@[instance_reducible]
noncomputable def beforeCompatibleInvariantMetric :
    MetricSpace (s.beforeProjectiveGroup (G := G) (α := α) (γ := γ)) :=
  MetricSpace.induced Subtype.val Subtype.val_injective s.beforeModelInvariantMetric

theorem beforeCompatibleInvariantMetric_uniformity :
    (s.beforeCompatibleInvariantMetric (G := G) (α := α) (γ := γ)).toUniformSpace =
      (inferInstance : UniformSpace (s.beforeProjectiveGroup (G := G) (α := α) (γ := γ))) := rfl

theorem beforeCompatibleInvariantMetric_complete [CompleteSpace G] :
    @CompleteSpace (s.beforeProjectiveGroup (G := G) (α := α) (γ := γ))
      s.beforeCompatibleInvariantMetric.toUniformSpace := by
  rw [s.beforeCompatibleInvariantMetric_uniformity]
  exact (s.isClosed_beforeCompatible (G := G) (α := α) (γ := γ)).completeSpace_coe

theorem beforeCompatibleInvariantMetric_mul_left_isometry
    (c : s.beforeProjectiveGroup (G := G) (α := α) (γ := γ)) :
    letI : MetricSpace (s.beforeProjectiveGroup (G := G) (α := α) (γ := γ)) :=
      s.beforeCompatibleInvariantMetric
    Isometry (fun z : s.beforeProjectiveGroup (G := G) (α := α) (γ := γ) ↦ c * z) := by
  let : MetricSpace (s.BeforeModel (G := G) α γ) := s.beforeModelInvariantMetric
  let : MetricSpace (s.beforeProjectiveGroup (G := G) (α := α) (γ := γ)) :=
    s.beforeCompatibleInvariantMetric
  apply isometry_iff_dist_eq.2
  intro x y
  change dist (c.val * x.val) (c.val * y.val) = dist x.val y.val
  exact (s.beforeModelInvariantMetric_mul_left_isometry c.val).dist_eq x.val y.val

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem
