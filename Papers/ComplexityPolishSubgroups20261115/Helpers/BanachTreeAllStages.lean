module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachTreePositiveLabels
public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachTreeAlgebra

/-!
# Uniform zero and positive stage structures on the actual leaf carrier

These definitions select the proved c0 zero model or the proved closed positive
model. All norm, topology, completeness and separability assertions refer to the
same selected metric. No Banach property of a tree stage is a caller premise.
-/

@[expose] public section

set_option autoImplicit false

namespace Papers.ComplexityPolishSubgroups20261115.BanachTree

open TopologicalSpace
open SequenceGroups

variable (s : CofinalSystem) {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {α : CountableOrdinal}

/-- A genuine normed additive group for every actual stage, including zero. -/
@[instance_reducible]
noncomputable def allStageNormedAddCommGroup (γ : Ordinal) :
    NormedAddCommGroup (treeSpace s (Z := Z) (α := α) γ) :=
  if hγ : γ = 0 then by
    subst γ
    exact zeroTreeNormedAddCommGroup s
  else treeNormedAddCommGroup s hγ

/-- The selected zero vector is the literal zero leaf assignment. -/
theorem allStage_zero_val (γ : Ordinal) :
    let := allStageNormedAddCommGroup s (Z := Z) (α := α) γ
    (0 : treeSpace s (Z := Z) (α := α) γ).val = 0 := by
  unfold allStageNormedAddCommGroup
  split_ifs with hγ
  · subst γ
    rfl
  · exact tree_zero_val s hγ

/-- The all-stage additive operations remain actual pointwise leaf addition. -/
theorem allStage_add_val (γ : Ordinal)
    (x y : treeSpace s (Z := Z) (α := α) γ) :
    let := allStageNormedAddCommGroup s (Z := Z) (α := α) γ
    (x + y).val = x.val + y.val := by
  unfold allStageNormedAddCommGroup
  split_ifs with hγ
  · subst γ
    funext u
    change leafRepresentative s x u + leafRepresentative s y u = x.val u + y.val u
    rw [leafRepresentative_eval, leafRepresentative_eval]
  · exact tree_add_val s hγ x y

/-- Scalar closure is derived from the actual zero or positive source model. -/
theorem treeCarrier_smul_mem (γ : Ordinal) (c : ℝ) (x : s.Ambient α Z)
    (hx : x ∈ treeCarrier s γ) : c • x ∈ treeCarrier s γ := by
  by_cases hγ : γ = 0
  · subst γ
    obtain ⟨f, hf⟩ := (mem_treeCarrier_zero s x).1 hx
    apply (mem_treeCarrier_zero s (c • x)).2
    refine ⟨c • f, fun u ↦ ?_⟩
    change c • f u = c • x u
    rw [hf u]
  · exact (treeSubmodule s hγ).smul_mem c hx

/-- Scalar multiplication is defined directly on leaf assignments. -/
@[instance_reducible]
def allStageSMul (γ : Ordinal) : SMul ℝ (treeSpace s (Z := Z) (α := α) γ) where
  smul c x := ⟨c • x.val, treeCarrier_smul_mem s γ c x.val x.property⟩

/-- Pull back the actual pointwise module along the injective leaf additive map. -/
@[instance_reducible]
noncomputable def allStageModule (γ : Ordinal) :
    let := allStageNormedAddCommGroup s (Z := Z) (α := α) γ
    Module ℝ (treeSpace s (Z := Z) (α := α) γ) := by
  let := allStageNormedAddCommGroup s (Z := Z) (α := α) γ
  let := allStageSMul s (Z := Z) (α := α) γ
  let f : treeSpace s (Z := Z) (α := α) γ →+ s.Ambient α Z :=
    { toFun := Subtype.val
      map_zero' := allStage_zero_val s γ
      map_add' := allStage_add_val s γ }
  exact Function.Injective.module ℝ f Subtype.val_injective (fun _ _ ↦ rfl)

/-- Every selected norm is exactly the manuscript's prescribed norm. -/
theorem allStage_norm (γ : Ordinal) (x : treeSpace s (Z := Z) (α := α) γ) :
    let := allStageNormedAddCommGroup s (Z := Z) (α := α) γ
    ‖x‖ = prescribedNorm s x := by
  unfold allStageNormedAddCommGroup
  split_ifs with hγ
  · subst γ
    exact zeroTreeNormedAddCommGroup_norm s x
  · exact treeNormedAddCommGroup_norm s hγ x

/-- Pointwise scaling has the exact prescribed norm, proved in the actual source models. -/
theorem prescribedNorm_pointwise_smul (γ : Ordinal) (c : ℝ)
    (x : treeSpace s (Z := Z) (α := α) γ) :
    prescribedNorm s ((allStageSMul s γ).smul c x) = ‖c‖ * prescribedNorm s x := by
  by_cases hγ : γ = 0
  · subst γ
    let := zeroTreeNormedAddCommGroup s (Z := Z) (α := α)
    let := zeroTreeNormedSpace s (Z := Z) (α := α)
    have heq : (allStageSMul s 0).smul c x = c • x := by
      apply Subtype.ext
      funext u
      change c • x.val u = c • leafRepresentative s x u
      rw [leafRepresentative_eval]
    rw [heq, ← zeroTreeNormedAddCommGroup_norm s (c • x),
      ← zeroTreeNormedAddCommGroup_norm s x]
    exact norm_smul c x
  · let := treeNormedAddCommGroup s (Z := Z) (α := α) hγ
    let := treeNormedSpace s (Z := Z) (α := α) hγ
    have heq : (allStageSMul s γ).smul c x = c • x :=
      Subtype.ext (tree_smul_val s hγ c x).symm
    rw [heq, ← treeNormedAddCommGroup_norm s hγ (c • x),
      ← treeNormedAddCommGroup_norm s hγ x]
    exact norm_smul c x

/-- The real normed-space structure has the directly defined pointwise module data. -/
@[instance_reducible]
noncomputable def allStageNormedSpace (γ : Ordinal) :
    let := allStageNormedAddCommGroup s (Z := Z) (α := α) γ
    NormedSpace ℝ (treeSpace s (Z := Z) (α := α) γ) := by
  let := allStageNormedAddCommGroup s (Z := Z) (α := α) γ
  let := allStageModule s (Z := Z) (α := α) γ
  refine { toModule := allStageModule s γ, norm_smul_le := ?_ }
  intro c x
  change ‖(allStageSMul s γ).smul c x‖ ≤ ‖c‖ * ‖x‖
  rw [allStage_norm, allStage_norm]
  exact (prescribedNorm_pointwise_smul s γ c x).le

/-- The selected metric topology is exactly the independently defined source norm topology. -/
theorem allStage_topology (γ : Ordinal) :
    let m := (allStageNormedAddCommGroup s (Z := Z) (α := α) γ).toMetricSpace
    m.toUniformSpace.toTopologicalSpace = treeTopology s γ := by
  by_cases hγ : γ = 0
  · subst γ
    simpa (config := { instances := true }) only
      [allStageNormedAddCommGroup, dif_pos rfl] using
      (zeroTreeNormedAddCommGroup_topology s (Z := Z) (α := α))
  · simpa (config := { instances := true }) only
      [allStageNormedAddCommGroup, dif_neg hγ] using
      (treeNormedAddCommGroup_topology s (Z := Z) (α := α) hγ)

/-- Completeness of every stage for the actual selected norm uniformity. -/
theorem allStage_complete [CompleteSpace Z] (γ : Ordinal) :
    @CompleteSpace (treeSpace s (Z := Z) (α := α) γ)
      (allStageNormedAddCommGroup s (Z := Z) (α := α) γ).toMetricSpace.toUniformSpace := by
  unfold allStageNormedAddCommGroup
  by_cases hγ : γ = 0
  · subst γ
    rw [dif_pos rfl]
    exact zeroTreeNormedAddCommGroup_complete s (Z := Z) (α := α)
  · rw [dif_neg hγ]
    exact treeNormedAddCommGroup_complete s (Z := Z) (α := α) hγ

/-- Separability of every stage for precisely the same norm topology. -/
theorem allStage_separable [SeparableSpace Z] (γ : Ordinal) :
    let m := (allStageNormedAddCommGroup s (Z := Z) (α := α) γ).toMetricSpace
    @SeparableSpace (treeSpace s (Z := Z) (α := α) γ) m.toUniformSpace.toTopologicalSpace := by
  by_cases hγ : γ = 0
  · subst γ
    simpa (config := { instances := true }) only
      [allStageNormedAddCommGroup, dif_pos rfl] using
      (zeroTreeNormedAddCommGroup_separable s (Z := Z) (α := α))
  · simpa (config := { instances := true }) only
      [allStageNormedAddCommGroup, dif_neg hγ] using
      (treeNormedAddCommGroup_separable s (Z := Z) (α := α) hγ)

/-- The all-stage scalar action remains the actual pointwise real scalar action. -/
theorem allStage_smul_val (γ : Ordinal) (c : ℝ)
    (x : treeSpace s (Z := Z) (α := α) γ) :
    let := allStageNormedAddCommGroup s (Z := Z) (α := α) γ
    let := allStageNormedSpace s (Z := Z) (α := α) γ
    (c • x).val = c • x.val := rfl

end Papers.ComplexityPolishSubgroups20261115.BanachTree
