module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachTreeSeparability

/-!
# Pointwise algebra and the actual rank-zero normed space

The transferred operations are compared with the original ambient leaf operations.
Rank zero is constructed directly from the actual discrete C0 leaf space, retaining
its exact norm and topology. No algebraic closure or Banach property is a premise.
-/

@[expose] public section

set_option autoImplicit false

namespace Papers.ComplexityPolishSubgroups20261115.BanachTree

open Set Filter Topology TopologicalSpace
open scoped Ordinal ZeroAtInfty
open SequenceGroups

variable (s : CofinalSystem) {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {α : CountableOrdinal}

theorem tree_zero_val {γ : Ordinal} (hγ : γ ≠ 0) :
    let := treeNormedAddCommGroup s (Z := Z) (α := α) hγ
    (0 : treeSpace s (Z := Z) (α := α) γ).val = 0 := by
  let := treeNormedAddCommGroup s (Z := Z) (α := α) hγ
  change modelLeafLinear s γ (0 : CoordinateModel s (Z := Z) (α := α) γ) = 0
  exact (modelLeafLinear s γ).map_zero

theorem tree_neg_val {γ : Ordinal} (hγ : γ ≠ 0)
    (x : treeSpace s (Z := Z) (α := α) γ) :
    let := treeNormedAddCommGroup s (Z := Z) (α := α) hγ
    (-x).val = -x.val := by
  let := treeNormedAddCommGroup s (Z := Z) (α := α) hγ
  change modelLeafLinear s γ (-(treeToCompatible s hγ x).val) = -x.val
  exact ((modelLeafLinear s γ).map_neg (treeToCompatible s hγ x).val).trans
    (congrArg (fun f : s.Ambient α Z ↦ -f) (modelLeaf_treeToCompatible s hγ x))

theorem tree_smul_val {γ : Ordinal} (hγ : γ ≠ 0) (c : ℝ)
    (x : treeSpace s (Z := Z) (α := α) γ) :
    let := treeNormedAddCommGroup s (Z := Z) (α := α) hγ
    let := treeNormedSpace s (Z := Z) (α := α) hγ
    (c • x).val = c • x.val := by
  let := treeNormedAddCommGroup s (Z := Z) (α := α) hγ
  let := treeNormedSpace s (Z := Z) (α := α) hγ
  change modelLeafLinear s γ (c • (treeToCompatible s hγ x).val) = c • x.val
  rw [(modelLeafLinear s γ).map_smul, modelLeaf_treeToCompatible]

/-- Positive-stage linear closure on the literal leaf carrier is locally derived. -/
noncomputable def treeSubmodule {γ : Ordinal} (hγ : γ ≠ 0) :
    Submodule ℝ (s.Ambient α Z) where
  carrier := treeCarrier s γ
  zero_mem' := by
    let := treeNormedAddCommGroup s (Z := Z) (α := α) hγ
    have h := (0 : treeSpace s (Z := Z) (α := α) γ).property
    simpa only [tree_zero_val s hγ] using h
  add_mem' := by
    intro x y hx hy
    let := treeNormedAddCommGroup s (Z := Z) (α := α) hγ
    have h := ((⟨x, hx⟩ : treeSpace s (Z := Z) (α := α) γ) + ⟨y, hy⟩).property
    simpa only [tree_add_val s hγ] using h
  smul_mem' := by
    intro c x hx
    let := treeNormedAddCommGroup s (Z := Z) (α := α) hγ
    let := treeNormedSpace s (Z := Z) (α := α) hγ
    have h := (c • (⟨x, hx⟩ : treeSpace s (Z := Z) (α := α) γ)).property
    simpa only [tree_smul_val s hγ] using h

@[simp] theorem mem_treeSubmodule {γ : Ordinal} (hγ : γ ≠ 0) (x : s.Ambient α Z) :
    x ∈ treeSubmodule s hγ ↔ x ∈ treeCarrier s γ := Iff.rfl

/-- Rank-zero normed structure on the same literal leaf carrier. -/
@[instance_reducible]
noncomputable def zeroTreeNormedAddCommGroup :
    NormedAddCommGroup (treeSpace s (Z := Z) (α := α) 0) :=
  (zeroTreeEquiv s).normedAddCommGroup

@[instance_reducible]
noncomputable def zeroTreeNormedSpace :
    let := zeroTreeNormedAddCommGroup s (Z := Z) (α := α)
    NormedSpace ℝ (treeSpace s (Z := Z) (α := α) 0) := by
  let := zeroTreeNormedAddCommGroup s (Z := Z) (α := α)
  exact (zeroTreeEquiv s).normedSpace ℝ

theorem zeroTreeNormedAddCommGroup_norm (x : treeSpace s (Z := Z) (α := α) 0) :
    let := zeroTreeNormedAddCommGroup s (Z := Z) (α := α)
    ‖x‖ = prescribedNorm s x := by
  let := zeroTreeNormedAddCommGroup s (Z := Z) (α := α)
  change ‖zeroTreeEquiv s x‖ = prescribedNorm s x
  exact norm_zeroTreeEquiv s x

theorem zeroTreeNormedAddCommGroup_topology :
    let m := (zeroTreeNormedAddCommGroup s (Z := Z) (α := α)).toMetricSpace
    m.toUniformSpace.toTopologicalSpace = treeTopology s 0 := by
  change TopologicalSpace.induced (zeroTreeEquiv s) _ = treeTopology s 0
  exact (zero_treeTopology_eq_induced s).symm

theorem zeroTreeNormedAddCommGroup_complete [CompleteSpace Z] :
    @CompleteSpace (treeSpace s (Z := Z) (α := α) 0)
      (zeroTreeNormedAddCommGroup s (Z := Z) (α := α)).toMetricSpace.toUniformSpace := by
  let := zeroTreeNormedAddCommGroup s (Z := Z) (α := α)
  let e : treeSpace s (Z := Z) (α := α) 0 ≃ᵢ DiscreteC0 (s.Leaf α) Z :=
    { toEquiv := zeroTreeEquiv s
      isometry_toFun := fun _ _ ↦ rfl }
  exact e.completeSpace

theorem zeroTreeNormedAddCommGroup_separable [SeparableSpace Z] :
    let m := (zeroTreeNormedAddCommGroup s (Z := Z) (α := α)).toMetricSpace
    @SeparableSpace (treeSpace s (Z := Z) (α := α) 0) m.toUniformSpace.toTopologicalSpace := by
  let := zeroTreeNormedAddCommGroup s (Z := Z) (α := α)
  let metric := (zeroTreeNormedAddCommGroup s (Z := Z) (α := α)).toMetricSpace
  let : TopologicalSpace (treeSpace s (Z := Z) (α := α) 0) :=
    metric.toUniformSpace.toTopologicalSpace
  have hi : Isometry (zeroTreeEquiv s (Z := Z) (α := α)) := by intro x y; rfl
  exact hi.isEmbedding.separableSpace

end Papers.ComplexityPolishSubgroups20261115.BanachTree
