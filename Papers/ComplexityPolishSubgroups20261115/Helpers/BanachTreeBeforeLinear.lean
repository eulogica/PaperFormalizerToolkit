module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachTreeBeforeTopology
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Topology.Algebra.IsUniformGroup.Constructions

/-!
# Pointwise linear structure on the literal projective intersection

The actual closed product model transports the operations to the literal leaf
carrier. Evaluation identities identify them with pointwise operations. The
continuous linear equivalence uses the independently defined projective topology.
Local convexity and uniform additivity are proved, rather than assumed.
-/

@[expose] public section

set_option autoImplicit false

namespace Papers.ComplexityPolishSubgroups20261115.BanachTree

open Set Topology TopologicalSpace
open SequenceGroups

variable (s : CofinalSystem) {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {α γ : CountableOrdinal}

/-- Transport the actual closed model's additive group to the literal intersection. -/
@[instance_reducible]
noncomputable def beforeAddCommGroup (hγ : γ.val ≠ 0) :
    AddCommGroup (beforeSpace s (Z := Z) (α := α) γ.val) :=
  (beforeCoordinateEquiv s hγ).addCommGroup

/-- The module structure transported through the same actual coordinate equivalence. -/
@[instance_reducible]
noncomputable def beforeModule (hγ : γ.val ≠ 0) :
    let := beforeAddCommGroup s (Z := Z) (α := α) hγ
    Module ℝ (beforeSpace s (Z := Z) (α := α) γ.val) := by
  let := beforeAddCommGroup s (Z := Z) (α := α) hγ
  exact (beforeCoordinateEquiv s hγ).module ℝ

/-- This linear equivalence is the already constructed actual coordinate map. -/
noncomputable def beforeLinearEquiv (hγ : γ.val ≠ 0) :
    let := beforeAddCommGroup s (Z := Z) (α := α) hγ
    let := beforeModule s (Z := Z) (α := α) hγ
    beforeSpace s (Z := Z) (α := α) γ.val ≃ₗ[ℝ]
      beforeCompatibleSubmodule s (Z := Z) (α := α) γ := by
  let := beforeAddCommGroup s (Z := Z) (α := α) hγ
  let := beforeModule s (Z := Z) (α := α) hγ
  exact (beforeCoordinateEquiv s hγ).linearEquiv ℝ

/-- The inherited closed-subspace uniformity is the actual additive product uniformity. -/
theorem beforeCompatible_uniformAddGroup (γ : CountableOrdinal) :
    IsUniformAddGroup (beforeCompatibleSubmodule s (Z := Z) (α := α) γ) :=
  IsUniformInducing.isUniformAddGroup
    (beforeCompatibleSubmodule s (Z := Z) (α := α) γ).subtype.toAddMonoidHom ⟨rfl⟩

section Pointwise

variable (hγ : γ.val ≠ 0)

theorem before_zero_val :
    let := beforeAddCommGroup s (Z := Z) (α := α) hγ
    (0 : beforeSpace s (Z := Z) (α := α) γ.val).val = 0 := by
  let := beforeAddCommGroup s (Z := Z) (α := α) hγ
  change beforeLeafLinear s γ (0 : beforeCompatibleSubmodule s γ) = 0
  exact (beforeLeafLinear s γ).map_zero

theorem before_add_val (x y : beforeSpace s (Z := Z) (α := α) γ.val) :
    let := beforeAddCommGroup s (Z := Z) (α := α) hγ
    (x + y).val = x.val + y.val := by
  let := beforeAddCommGroup s (Z := Z) (α := α) hγ
  change beforeLeafLinear s γ (beforeToCompatible s hγ x + beforeToCompatible s hγ y) = _
  rw [(beforeLeafLinear s γ).map_add, beforeLeaf_beforeToCompatible,
    beforeLeaf_beforeToCompatible]

theorem before_neg_val (x : beforeSpace s (Z := Z) (α := α) γ.val) :
    let := beforeAddCommGroup s (Z := Z) (α := α) hγ
    (-x).val = -x.val := by
  let := beforeAddCommGroup s (Z := Z) (α := α) hγ
  change beforeLeafLinear s γ (-beforeToCompatible s hγ x) = -x.val
  exact ((beforeLeafLinear s γ).map_neg (beforeToCompatible s hγ x)).trans
    (congrArg (fun f : s.Ambient α Z ↦ -f) (beforeLeaf_beforeToCompatible s hγ x))

theorem before_smul_val (c : ℝ) (x : beforeSpace s (Z := Z) (α := α) γ.val) :
    let := beforeAddCommGroup s (Z := Z) (α := α) hγ
    let := beforeModule s (Z := Z) (α := α) hγ
    (c • x).val = c • x.val := by
  let := beforeAddCommGroup s (Z := Z) (α := α) hγ
  let := beforeModule s (Z := Z) (α := α) hγ
  change beforeLeafLinear s γ (c • beforeToCompatible s hγ x) = c • x.val
  rw [(beforeLeafLinear s γ).map_smul, beforeLeaf_beforeToCompatible]

/-- The actual linear coordinate equivalence with exactly the source projective topology. -/
noncomputable def beforeContinuousLinearEquiv :
    let := beforeAddCommGroup s (Z := Z) (α := α) hγ
    let := beforeModule s (Z := Z) (α := α) hγ
    let := beforeTopology s (Z := Z) (α := α) γ.val
    beforeSpace s (Z := Z) (α := α) γ.val ≃L[ℝ]
      beforeCompatibleSubmodule s (Z := Z) (α := α) γ := by
  let := beforeAddCommGroup s (Z := Z) (α := α) hγ
  let := beforeModule s (Z := Z) (α := α) hγ
  let : TopologicalSpace (beforeSpace s (Z := Z) (α := α) γ.val) := beforeTopology s γ.val
  exact
    { beforeLinearEquiv s hγ with
      continuous_toFun := (beforeCoordinateHomeomorph s hγ).continuous
      continuous_invFun := (beforeCoordinateHomeomorph s hγ).symm.continuous }

/-- Local convexity is inherited from actual normed factors and their closed submodule. -/
theorem before_locallyConvex :
    let := beforeAddCommGroup s (Z := Z) (α := α) hγ
    let := beforeModule s (Z := Z) (α := α) hγ
    let := beforeTopology s (Z := Z) (α := α) γ.val
    LocallyConvexSpace ℝ (beforeSpace s (Z := Z) (α := α) γ.val) := by
  let := beforeAddCommGroup s (Z := Z) (α := α) hγ
  let := beforeModule s (Z := Z) (α := α) hγ
  let : TopologicalSpace (beforeSpace s (Z := Z) (α := α) γ.val) := beforeTopology s γ.val
  exact (beforeCoordinateHomeomorph s hγ).isInducing.locallyConvexSpace
    (f := (beforeLinearEquiv s hγ).toLinearMap)

/-- The same source topology makes the pointwise additive group a topological group. -/
theorem before_topologicalAddGroup :
    let := beforeAddCommGroup s (Z := Z) (α := α) hγ
    let := beforeTopology s (Z := Z) (α := α) γ.val
    IsTopologicalAddGroup (beforeSpace s (Z := Z) (α := α) γ.val) := by
  let := beforeAddCommGroup s (Z := Z) (α := α) hγ
  let : TopologicalSpace (beforeSpace s (Z := Z) (α := α) γ.val) := beforeTopology s γ.val
  exact (beforeCoordinateHomeomorph s hγ).isInducing.topologicalAddGroup
    (beforeLinearEquiv s hγ).toAddMonoidHom

/-- Scalar multiplication is jointly continuous for the exact source topology. -/
theorem before_continuousSMul :
    let := beforeAddCommGroup s (Z := Z) (α := α) hγ
    let := beforeModule s (Z := Z) (α := α) hγ
    let := beforeTopology s (Z := Z) (α := α) γ.val
    ContinuousSMul ℝ (beforeSpace s (Z := Z) (α := α) γ.val) := by
  let := beforeAddCommGroup s (Z := Z) (α := α) hγ
  let := beforeModule s (Z := Z) (α := α) hγ
  let : TopologicalSpace (beforeSpace s (Z := Z) (α := α) γ.val) := beforeTopology s γ.val
  exact (beforeCoordinateHomeomorph s hγ).isInducing.continuousSMul continuous_id
    (fun {c x} ↦ (beforeLinearEquiv s hγ).map_smul c x)

/-- Completeness uses a genuine additive-group uniformity, not an arbitrary compatible one. -/
theorem before_uniformAddGroup :
    let := beforeAddCommGroup s (Z := Z) (α := α) hγ
    @IsUniformAddGroup (beforeSpace s (Z := Z) (α := α) γ.val)
      (beforeProjectiveUniformity s hγ) inferInstance := by
  let := beforeAddCommGroup s (Z := Z) (α := α) hγ
  let : UniformSpace (beforeSpace s (Z := Z) (α := α) γ.val) :=
    beforeProjectiveUniformity s hγ
  have := beforeCompatible_uniformAddGroup s (Z := Z) (α := α) γ
  exact IsUniformInducing.isUniformAddGroup (beforeLinearEquiv s hγ).toAddMonoidHom ⟨rfl⟩

end Pointwise

end Papers.ComplexityPolishSubgroups20261115.BanachTree
