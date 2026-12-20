module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachTreeBeforeFrechet

/-!
# Actual node values are bounded and continuous on the weighted source stages

The positive-stage proof uses evaluation of the actual row coordinate at infinity.
The zero-stage proof uses the exact c0 leaf coordinate. No continuity premise or
ambient leaf-product topology is substituted for the prescribed norm topology.
-/

@[expose] public section

set_option autoImplicit false

namespace Papers.ComplexityPolishSubgroups20261115.BanachTree

open Set Topology TopologicalSpace
open scoped OnePoint
open SequenceGroups

variable (s : CofinalSystem) {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {α : CountableOrdinal} {γ : Ordinal}

/-- The actual node value is the infinity evaluation of its actual convergent row. -/
theorem nodeValue_eq_rowCoordinate (hγ : γ ≠ 0)
    (x : treeSpace s (Z := Z) (α := α) γ) (u : s.Node α)
    (hu : (s.level u).val ≤ γ) :
    nodeValue s x.val u = rowRepresentative s hγ x ⟨u, hu⟩ ∞ :=
  (rowRepresentative_apply s hγ x ⟨u, hu⟩ ∞).symm

/-- The manuscript's exact constant-one node bound in the prescribed norm. -/
theorem nodeValue_norm_le (x : treeSpace s (Z := Z) (α := α) γ)
    (u : s.Node α) (hu : (s.level u).val ≤ γ) :
    ‖nodeValue s x.val u‖ ≤ prescribedNorm s x := by
  by_cases hγ : γ = 0
  · subst γ
    let l : s.Leaf α := ⟨u, le_antisymm hu zero_le⟩
    have heq : nodeValue s x.val u = leafRepresentative s x l := by
      change nodeValue s x.val l.val = leafRepresentative s x l
      rw [nodeValue_leaf, leafRepresentative_eval]
    rw [heq, prescribedNorm, dif_pos rfl]
    exact norm_discreteC0_apply_le _ l
  · rw [nodeValue_eq_rowCoordinate s hγ x u hu]
    calc
      ‖rowRepresentative s hγ x ⟨u, hu⟩ ∞‖ ≤ ‖rowRepresentative s hγ x ⟨u, hu⟩‖ :=
        (rowRepresentative s hγ x ⟨u, hu⟩).norm_coe_le_norm ∞
      _ ≤ ‖rowRepresentative s hγ x‖ := norm_discreteC0_apply_le _ _
      _ ≤ prescribedNorm s x := by
        rw [prescribedNorm, dif_neg hγ]
        exact le_max_left _ _

/-- Every node of rank at most gamma is continuous for the exact stage source topology. -/
theorem continuous_nodeValue (u : s.Node α) (hu : (s.level u).val ≤ γ) :
    @Continuous (treeSpace s (Z := Z) (α := α) γ) Z
      (treeTopology s γ) inferInstance (fun x ↦ nodeValue s x.val u) := by
  let : TopologicalSpace (treeSpace s (Z := Z) (α := α) γ) := treeTopology s γ
  by_cases hγ : γ = 0
  · subst γ
    let l : s.Leaf α := ⟨u, le_antisymm hu zero_le⟩
    have hc : Continuous (fun x : treeSpace s (Z := Z) (α := α) 0 ↦
        leafRepresentative s x l) :=
      (continuous_discreteC0_eval (V := Z) l).comp (zeroTreeHomeomorph s).continuous
    convert hc using 1
    funext x
    change nodeValue s x.val l.val = leafRepresentative s x l
    rw [nodeValue_leaf, leafRepresentative_eval]
  · have hc : Continuous (fun x : treeSpace s (Z := Z) (α := α) γ ↦
        (treeToCompatible s hγ x).val.1 ⟨u, hu⟩ ∞) :=
      ((continuous_modelRow s (Z := Z) (⟨u, hu⟩ : LevelNode s γ) ∞).comp
        continuous_subtype_val).comp (treeCoordinateHomeomorph s hγ).continuous
    convert hc using 1
    funext x
    exact (nodeValue_eq_rowCoordinate s hγ x u hu)

end Papers.ComplexityPolishSubgroups20261115.BanachTree
