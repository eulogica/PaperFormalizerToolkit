module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachTreeRestriction

/-!
# Exact positive-stage leaf range, coordinate norm and topology

Both directions use the actual weighted node values and the actual c0 witnesses.
The inverse does not assume a range equality or any Banach/Polish property.
Rank zero has its separate literal c0 carrier; the equivalence here is stated for
positive stages exactly where both printed c0 coordinate families define the norm.
-/

@[expose] public section

set_option autoImplicit false

namespace Papers.ComplexityPolishSubgroups20261115.BanachTree

open Set Filter Topology
open scoped Ordinal OnePoint ZeroAtInfty
open SequenceGroups

variable (s : CofinalSystem) {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {α : CountableOrdinal}

/-- Every actual positive-stage element supplies a concrete compatible model. -/
noncomputable def treeToCompatible {γ : Ordinal} (hγ : γ ≠ 0)
    (x : treeSpace s (Z := Z) (α := α) γ) :
    compatibleSubmodule s (Z := Z) (α := α) γ := by
  refine ⟨(rowRepresentative s hγ x, crossingRepresentative s hγ x), ?_, ?_, ?_⟩
  · intro u hu t
    change rowRepresentative s hγ x u t = rowRepresentative s hγ x u ∞
    rw [rowRepresentative_apply, rowRepresentative_apply]
    refine OnePoint.rec rfl (fun n ↦ ?_) t
    rw [rowFunction_nat, rowFunction_infty, row, dif_pos hu,
      nodeValue_eq, valueStep, dif_pos hu]
  · intro u hu n
    change rowRepresentative s hγ x u n =
      weight n • rowRepresentative s hγ x (childLevelNode s u hu n) ∞
    rw [rowRepresentative_apply, rowFunction_nat, row_positive s x.val u.val hu n,
      rowRepresentative_apply, rowFunction_infty]
    rfl
  · intro p
    change crossingRepresentative s hγ x p =
      weight p.val.2 • rowRepresentative s hγ x (crossingChild s p) ∞
    rw [rowRepresentative_apply, rowFunction_infty]
    change c0Representative (f := crossingValue s (γ := γ) x.val) _ p = _
    exact c0Representative_apply (f := crossingValue s (γ := γ) x.val) _ p

/-- The constructed inverse recovers the exact original leaf assignment. -/
theorem modelLeaf_treeToCompatible {γ : Ordinal} (hγ : γ ≠ 0)
    (x : treeSpace s (Z := Z) (α := α) γ) :
    modelLeafLinear s γ (treeToCompatible s hγ x).val = x.val := by
  funext u
  change rowRepresentative s hγ x
    ⟨u.val, by simpa only [u.property] using (zero_le : (0 : Ordinal) ≤ γ)⟩ ∞ = x.val u
  rw [rowRepresentative_apply, rowFunction_infty]
  exact nodeValue_leaf s x.val u

/-- There is no extra compatible-model data beyond the actual leaf assignment. -/
theorem modelLeafLinear_injective (γ : Ordinal) :
    Function.Injective (fun z : compatibleSubmodule s (Z := Z) (α := α) γ ↦
      modelLeafLinear s γ z.val) := by
  intro z w h
  have hr : z.val.1 = w.val.1 := by
    apply DFunLike.ext
    intro u
    apply ContinuousMap.ext
    intro t
    calc
      z.val.1 u t = rowFunction s (modelLeafLinear s γ z.val) u.val t :=
        modelRow_eq_rowFunction s z u t
      _ = rowFunction s (modelLeafLinear s γ w.val) u.val t :=
        congrArg (fun x ↦ rowFunction s x u.val t) h
      _ = w.val.1 u t := (modelRow_eq_rowFunction s w u t).symm
  have hc : z.val.2 = w.val.2 := by
    apply DFunLike.ext
    intro p
    rw [z.property.2.2 p, w.property.2.2 p, hr]
  exact Subtype.ext (Prod.ext hr hc)

/-- The closed model's actual leaf range is the literal recursive stage carrier. -/
theorem range_modelLeafLinear {γ : Ordinal} (hγ : γ ≠ 0) :
    Set.range (fun z : compatibleSubmodule s (Z := Z) (α := α) γ ↦
      modelLeafLinear s γ z.val) = treeCarrier s γ := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact modelLeaf_mem_treeCarrier s z
  · intro hx
    exact ⟨treeToCompatible s hγ ⟨x, hx⟩, modelLeaf_treeToCompatible s hγ ⟨x, hx⟩⟩

/-- The actual carrier equivalence, with both inverse identities proved locally. -/
noncomputable def treeCoordinateEquiv {γ : Ordinal} (hγ : γ ≠ 0) :
    treeSpace s (Z := Z) (α := α) γ ≃ compatibleSubmodule s (Z := Z) (α := α) γ where
  toFun := treeToCompatible s hγ
  invFun := compatibleToTree s
  left_inv x := Subtype.ext (modelLeaf_treeToCompatible s hγ x)
  right_inv z := by
    apply modelLeafLinear_injective s γ
    exact modelLeaf_treeToCompatible s hγ (compatibleToTree s z)

/-- The inherited model norm is exactly the printed max-of-two-c0 norm. -/
theorem norm_treeCoordinateEquiv {γ : Ordinal} (hγ : γ ≠ 0)
    (x : treeSpace s (Z := Z) (α := α) γ) :
    ‖treeCoordinateEquiv s hγ x‖ = prescribedNorm s x := by
  rw [prescribedNorm, dif_neg hγ]
  rfl

/-- The chosen source topology is exactly induced by the actual carrier equivalence. -/
theorem treeTopology_eq_induced_coordinateEquiv {γ : Ordinal} (hγ : γ ≠ 0) :
    treeTopology s (Z := Z) (α := α) γ =
      TopologicalSpace.induced (treeCoordinateEquiv s (Z := Z) (α := α) hγ) inferInstance := by
  rw [treeTopology, dif_neg hγ]
  change TopologicalSpace.induced
      (fun x ↦ (rowRepresentative s hγ x, crossingRepresentative s hγ x)) _ =
    TopologicalSpace.induced (treeCoordinateEquiv s hγ)
      (TopologicalSpace.induced Subtype.val _)
  rw [induced_compose]
  rfl

/-- The actual graph/source-topology bridge, not an ambient subtype-topology substitution. -/
noncomputable def treeCoordinateHomeomorph {γ : Ordinal} (hγ : γ ≠ 0) :
    @Homeomorph (treeSpace s (Z := Z) (α := α) γ)
      (compatibleSubmodule s (Z := Z) (α := α) γ) (treeTopology s γ) inferInstance := by
  letI : TopologicalSpace (treeSpace s (Z := Z) (α := α) γ) := treeTopology s γ
  exact (treeCoordinateEquiv s hγ).toHomeomorphOfIsInducing
    ⟨treeTopology_eq_induced_coordinateEquiv s hγ⟩

end Papers.ComplexityPolishSubgroups20261115.BanachTree
