module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachTreeLeafRange
public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachTreeRowNorm

/-!
# The literal cross-stage norm inequality

The low-parent/high-parent crossing split gives the printed constant-one bound.
Rank zero is handled by the actual leaf c0 coordinate, with no target inequality
assumed. The source remains unverified until its guarded build and actual audit.
-/

@[expose] public section

set_option autoImplicit false

namespace Papers.ComplexityPolishSubgroups20261115.BanachTree

open Set
open scoped Ordinal OnePoint ZeroAtInfty
open SequenceGroups

/-- Exact sup-norm bounds on the actual discrete c0 space. -/
theorem norm_discreteC0_le_iff {I V : Type*} [NormedAddCommGroup V]
    (f : DiscreteC0 I V) {r : ℝ} (hr : 0 ≤ r) :
    ‖f‖ ≤ r ↔ ∀ i, ‖f i‖ ≤ r := by
  let : TopologicalSpace I := ⊥
  change ‖f.toBCF‖ ≤ r ↔ ∀ i, ‖f.toBCF i‖ ≤ r
  exact BoundedContinuousFunction.norm_le hr

variable (s : CofinalSystem) {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {α : CountableOrdinal}

/-- The actual inclusion on literal leaf carriers. -/
def treeInclusion {ξ γ : Ordinal} (hξγ : ξ ≤ γ)
    (x : treeSpace s (Z := Z) (α := α) γ) : treeSpace s (Z := Z) (α := α) ξ :=
  ⟨x.val, (treeCarrier_antitone s hξγ) x.property⟩

theorem leafRepresentative_eval {γ : Ordinal}
    (x : treeSpace s (Z := Z) (α := α) γ) (u : s.Leaf α) :
    leafRepresentative s x u = x.val u :=
  c0Representative_apply (f := x.val) _ u

theorem crossingRepresentative_eval {γ : Ordinal} (hγ : γ ≠ 0)
    (x : treeSpace s (Z := Z) (α := α) γ) (p : Crossing s (α := α) γ) :
    crossingRepresentative s hγ x p = crossingValue s x.val p :=
  c0Representative_apply (f := crossingValue s (γ := γ) x.val) _ p

/-- Earlier row coordinates are literally current row coordinates. -/
theorem rowRepresentative_inclusion {ξ γ : Ordinal} (hξγ : ξ ≤ γ)
    (hξ : ξ ≠ 0) (hγ : γ ≠ 0) (x : treeSpace s (Z := Z) (α := α) γ)
    (u : LevelNode s (α := α) ξ) :
    rowRepresentative s hξ (treeInclusion s hξγ x) u =
      rowRepresentative s hγ x ⟨u.val, u.property.trans hξγ⟩ := by
  apply ContinuousMap.ext
  intro t
  rw [rowRepresentative_apply, rowRepresentative_apply]
  rfl

theorem norm_rowRepresentative_inclusion_le {ξ γ : Ordinal} (hξγ : ξ ≤ γ)
    (hξ : ξ ≠ 0) (hγ : γ ≠ 0) (x : treeSpace s (Z := Z) (α := α) γ) :
    ‖rowRepresentative s hξ (treeInclusion s hξγ x)‖ ≤ ‖rowRepresentative s hγ x‖ := by
  apply (norm_discreteC0_le_iff _ (norm_nonneg _)).2
  intro u
  rw [rowRepresentative_inclusion s hξγ hξ hγ x u]
  exact norm_discreteC0_apply_le _ _

/-- Each lower crossing is bounded by its modeled parent row or a current crossing. -/
theorem norm_crossingRepresentative_inclusion_le {ξ γ : Ordinal} (hξγ : ξ < γ)
    (hξ : ξ ≠ 0) (hγ : γ ≠ 0) (x : treeSpace s (Z := Z) (α := α) γ) :
    ‖crossingRepresentative s hξ (treeInclusion s hξγ.le x)‖ ≤ prescribedNorm s x := by
  apply (norm_discreteC0_le_iff _ (prescribedNorm_nonneg s x)).2
  intro p
  rw [crossingRepresentative_eval]
  by_cases hp : (s.level p.val.1).val ≤ γ
  · let u : LevelNode s (α := α) γ := ⟨p.val.1, hp⟩
    have heq : crossingValue s (treeInclusion s hξγ.le x).val p =
        rowRepresentative s hγ x u p.val.2 := by
      rw [rowRepresentative_apply, rowFunction_nat,
        row_positive s x.val u.val (crossing_parent_positive s p)]
      rfl
    rw [heq]
    calc
      ‖rowRepresentative s hγ x u p.val.2‖ ≤ ‖rowRepresentative s hγ x u‖ :=
        (rowRepresentative s hγ x u).norm_coe_le_norm _
      _ ≤ ‖rowRepresentative s hγ x‖ := norm_discreteC0_apply_le _ u
      _ ≤ prescribedNorm s x := by
        simpa only [prescribedNorm, dif_neg hγ] using
          (le_max_left ‖rowRepresentative s hγ x‖ ‖crossingRepresentative s hγ x‖)
  · let q : Crossing s (α := α) γ :=
      ⟨p.val, p.property.1.trans hξγ, lt_of_not_ge hp⟩
    have heq : crossingValue s (treeInclusion s hξγ.le x).val p =
        crossingRepresentative s hγ x q := by
      rw [crossingRepresentative_eval]
      rfl
    rw [heq]
    calc
      ‖crossingRepresentative s hγ x q‖ ≤ ‖crossingRepresentative s hγ x‖ :=
        norm_discreteC0_apply_le _ q
      _ ≤ prescribedNorm s x := by
        simpa only [prescribedNorm, dif_neg hγ] using
          (le_max_right ‖rowRepresentative s hγ x‖ ‖crossingRepresentative s hγ x‖)

/-- The rank-zero leaf norm is also bounded by the current uniform-row family. -/
theorem norm_leafRepresentative_inclusion_le {γ : Ordinal} (hγ : γ ≠ 0)
    (x : treeSpace s (Z := Z) (α := α) γ) :
    ‖leafRepresentative s (treeInclusion s (zero_le : (0 : Ordinal) ≤ γ) x)‖ ≤
      prescribedNorm s x := by
  apply (norm_discreteC0_le_iff _ (prescribedNorm_nonneg s x)).2
  intro u
  let v : LevelNode s (α := α) γ :=
    ⟨u.val, by simpa only [u.property] using (zero_le : (0 : Ordinal) ≤ γ)⟩
  have heq : leafRepresentative s (treeInclusion s (zero_le : (0 : Ordinal) ≤ γ) x) u =
      rowRepresentative s hγ x v ∞ := by
    rw [leafRepresentative_eval, rowRepresentative_apply, rowFunction_infty]
    exact (nodeValue_leaf s x.val u).symm
  rw [heq]
  calc
    ‖rowRepresentative s hγ x v ∞‖ ≤ ‖rowRepresentative s hγ x v‖ :=
      (rowRepresentative s hγ x v).norm_coe_le_norm ∞
    _ ≤ ‖rowRepresentative s hγ x‖ := norm_discreteC0_apply_le _ v
    _ ≤ prescribedNorm s x := by
      simpa only [prescribedNorm, dif_neg hγ] using
        (le_max_left ‖rowRepresentative s hγ x‖ ‖crossingRepresentative s hγ x‖)

/-- The manuscript's exact constant-one norm domination on the literal inclusions. -/
theorem prescribedNorm_inclusion_le {ξ γ : Ordinal} (hξγ : ξ < γ)
    (x : treeSpace s (Z := Z) (α := α) γ) :
    prescribedNorm s (treeInclusion s hξγ.le x) ≤ prescribedNorm s x := by
  have hγ : γ ≠ 0 := ne_of_gt ((zero_le : (0 : Ordinal) ≤ ξ).trans_lt hξγ)
  by_cases hξ : ξ = 0
  · subst ξ
    rw [prescribedNorm, dif_pos rfl]
    exact norm_leafRepresentative_inclusion_le s hγ x
  · rw [prescribedNorm, dif_neg hξ]
    apply max_le
    · exact (norm_rowRepresentative_inclusion_le s hξγ.le hξ hγ x).trans (by
        simpa only [prescribedNorm, dif_neg hγ] using
          (le_max_left ‖rowRepresentative s hγ x‖ ‖crossingRepresentative s hγ x‖))
    · exact norm_crossingRepresentative_inclusion_le s hξγ hξ hγ x

end Papers.ComplexityPolishSubgroups20261115.BanachTree
