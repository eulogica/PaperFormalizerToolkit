module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachTreeLeafRange
public import Mathlib.Analysis.Normed.Module.TransferInstance

/-!
# Rank-zero coordinates and explicit positive-stage normed structures

The structures are transported through the actual proved carrier equivalences.
Their norms and topologies are compared explicitly with the separately defined
printed norm and source topology. No ambient leaf-product norm is substituted.
Separability and the final all-stage packaging remain separate obligations.
-/

@[expose] public section

set_option autoImplicit false

namespace Papers.ComplexityPolishSubgroups20261115.BanachTree

open Set Filter Topology
open scoped Ordinal OnePoint ZeroAtInfty
open SequenceGroups

variable (s : CofinalSystem) {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {α : CountableOrdinal}

/-- Rank zero is exactly the actual c0 leaf space, including its inverse. -/
noncomputable def zeroTreeEquiv :
    treeSpace s (Z := Z) (α := α) 0 ≃ DiscreteC0 (s.Leaf α) Z where
  toFun := leafRepresentative s
  invFun f := ⟨f, (mem_treeCarrier_zero s f).2 ⟨f, fun _ ↦ rfl⟩⟩
  left_inv x := by
    apply Subtype.ext
    funext u
    exact c0Representative_apply _ u
  right_inv f := by
    apply DFunLike.ext
    intro u
    exact c0Representative_apply _ u

theorem norm_zeroTreeEquiv (x : treeSpace s (Z := Z) (α := α) 0) :
    ‖zeroTreeEquiv s x‖ = prescribedNorm s x := by
  rw [prescribedNorm, dif_pos rfl]
  rfl

theorem zero_treeTopology_eq_induced :
    treeTopology s (Z := Z) (α := α) 0 =
      TopologicalSpace.induced (zeroTreeEquiv s (Z := Z) (α := α)) inferInstance := by
  rw [treeTopology, dif_pos rfl]
  rfl

/-- A genuine normed group on the literal positive-stage leaf carrier. -/
@[instance_reducible]
noncomputable def treeNormedAddCommGroup {γ : Ordinal} (hγ : γ ≠ 0) :
    NormedAddCommGroup (treeSpace s (Z := Z) (α := α) γ) :=
  (treeCoordinateEquiv s hγ).normedAddCommGroup

/-- The actual real normed-space structure, using the same transported metric. -/
@[instance_reducible]
noncomputable def treeNormedSpace {γ : Ordinal} (hγ : γ ≠ 0) :
    letI := treeNormedAddCommGroup s (Z := Z) (α := α) hγ
    NormedSpace ℝ (treeSpace s (Z := Z) (α := α) γ) := by
  let := treeNormedAddCommGroup s (Z := Z) (α := α) hγ
  exact (treeCoordinateEquiv s hγ).normedSpace ℝ

/-- This norm is exactly the printed norm, rather than a merely equivalent norm. -/
theorem treeNormedAddCommGroup_norm {γ : Ordinal} (hγ : γ ≠ 0)
    (x : treeSpace s (Z := Z) (α := α) γ) :
    letI := treeNormedAddCommGroup s (Z := Z) (α := α) hγ
    ‖x‖ = prescribedNorm s x := by
  let := treeNormedAddCommGroup s (Z := Z) (α := α) hγ
  change ‖treeCoordinateEquiv s hγ x‖ = prescribedNorm s x
  exact norm_treeCoordinateEquiv s hγ x

/-- The transported metric has exactly the independently defined source topology. -/
theorem treeNormedAddCommGroup_topology {γ : Ordinal} (hγ : γ ≠ 0) :
    let m := (treeNormedAddCommGroup s (Z := Z) (α := α) hγ).toMetricSpace
    m.toUniformSpace.toTopologicalSpace = treeTopology s γ := by
  change TopologicalSpace.induced (treeCoordinateEquiv s hγ) _ = treeTopology s γ
  exact (treeTopology_eq_induced_coordinateEquiv s hγ).symm

/-- Transported addition is actual pointwise addition on leaf assignments. -/
theorem tree_add_val {γ : Ordinal} (hγ : γ ≠ 0)
    (x y : treeSpace s (Z := Z) (α := α) γ) :
    letI := treeNormedAddCommGroup s (Z := Z) (α := α) hγ
    (x + y).val = x.val + y.val := by
  let := treeNormedAddCommGroup s (Z := Z) (α := α) hγ
  change modelLeafLinear s γ
    ((treeToCompatible s hγ x).val + (treeToCompatible s hγ y).val) = x.val + y.val
  rw [(modelLeafLinear s γ).map_add, modelLeaf_treeToCompatible, modelLeaf_treeToCompatible]

/-- Completeness follows from the actual model isometry and surjective range. -/
theorem treeNormedAddCommGroup_complete [CompleteSpace Z] {γ : Ordinal} (hγ : γ ≠ 0) :
    @CompleteSpace (treeSpace s (Z := Z) (α := α) γ)
      (treeNormedAddCommGroup s (Z := Z) (α := α) hγ).toMetricSpace.toUniformSpace := by
  let := treeNormedAddCommGroup s (Z := Z) (α := α) hγ
  let e : treeSpace s (Z := Z) (α := α) γ ≃ᵢ
      compatibleSubmodule s (Z := Z) (α := α) γ :=
    { toEquiv := treeCoordinateEquiv s hγ
      isometry_toFun := fun _ _ ↦ rfl }
  exact e.completeSpace

end Papers.ComplexityPolishSubgroups20261115.BanachTree
