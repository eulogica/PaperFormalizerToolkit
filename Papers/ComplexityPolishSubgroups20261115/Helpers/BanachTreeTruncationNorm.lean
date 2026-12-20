module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachTreeTruncationMembership

/-!
# Norm bounds for the literal finite-subtree truncation

The lower norms use direct coordinate deletion. For the strict-level top bound,
a boundary parent above gamma is controlled by an actual gamma-crossing coordinate.
No upper norm estimate is introduced as a hypothesis.
-/

@[expose] public section

set_option autoImplicit false

namespace Papers.ComplexityPolishSubgroups20261115.BanachTree

open Set Filter Topology
open scoped OnePoint
open SequenceGroups

variable (s : CofinalSystem) {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {α : CountableOrdinal}

/-- The actual stage element obtained from the literal leaf-coordinate mask. -/
noncomputable def truncatedTree {γ : Ordinal} (F : Finset (s.Node α))
    (x : treeSpace s (Z := Z) (α := α) γ)
    (hF : ∀ v ∈ F, (s.level v).val ≤ γ) (δ : Ordinal) :
    treeSpace s (Z := Z) (α := α) δ :=
  ⟨s.truncateLeaves F x.val, truncateLeaves_mem_treeCarrier s F x hF δ⟩

@[simp] theorem truncatedTree_val {γ : Ordinal} (F : Finset (s.Node α))
    (x : treeSpace s (Z := Z) (α := α) γ)
    (hF : ∀ v ∈ F, (s.level v).val ≤ γ) (δ : Ordinal) :
    (truncatedTree s F x hF δ).val = s.truncateLeaves F x.val := rfl

/-- The entire lower row-family norm decreases, retaining its actual compactified row norm. -/
theorem norm_rowRepresentative_truncated_le {ξ γ : Ordinal} (hξγ : ξ ≤ γ)
    (hξ : ξ ≠ 0) (F : Finset (s.Node α))
    (x : treeSpace s (Z := Z) (α := α) γ)
    (hF : ∀ v ∈ F, (s.level v).val ≤ γ) :
    ‖rowRepresentative s hξ (truncatedTree s F x hF ξ)‖ ≤
      ‖rowRepresentative s hξ (treeInclusion s hξγ x)‖ := by
  apply (norm_discreteC0_le_iff _ (norm_nonneg _)).2
  intro u
  apply (convergentRow_norm_le_iff _ _).2
  intro n
  rw [rowRepresentative_apply, rowFunction_nat]
  change ‖row s (s.truncateLeaves F x.val) u.val n‖ ≤ _
  refine (norm_row_truncateLeaves_le s F x.val u.val n).trans ?_
  have he : row s x.val u.val n =
      rowRepresentative s hξ (treeInclusion s hξγ x) u n := by
    rw [rowRepresentative_apply, rowFunction_nat]
    rfl
  rw [he]
  exact ((rowRepresentative s hξ (treeInclusion s hξγ x) u).norm_coe_le_norm n).trans
    (norm_discreteC0_apply_le _ u)

/-- The independent lower crossing-family norm decreases as well. -/
theorem norm_crossingRepresentative_truncated_le {ξ γ : Ordinal} (hξγ : ξ ≤ γ)
    (hξ : ξ ≠ 0) (F : Finset (s.Node α))
    (x : treeSpace s (Z := Z) (α := α) γ)
    (hF : ∀ v ∈ F, (s.level v).val ≤ γ) :
    ‖crossingRepresentative s hξ (truncatedTree s F x hF ξ)‖ ≤
      ‖crossingRepresentative s hξ (treeInclusion s hξγ x)‖ := by
  apply (norm_discreteC0_le_iff _ (norm_nonneg _)).2
  intro p
  rw [crossingRepresentative_eval]
  change ‖crossingValue s (s.truncateLeaves F x.val) p‖ ≤ _
  refine (norm_crossingValue_truncateLeaves_le s F x.val p).trans ?_
  have he : crossingValue s x.val p =
      crossingRepresentative s hξ (treeInclusion s hξγ x) p := by
    rw [crossingRepresentative_eval]
    rfl
  rw [he]
  exact norm_discreteC0_apply_le _ p

/-- Every norm through the input stage decreases, including rank zero. -/
theorem prescribedNorm_truncated_le {ξ γ : Ordinal} (hξγ : ξ ≤ γ)
    (F : Finset (s.Node α)) (x : treeSpace s (Z := Z) (α := α) γ)
    (hF : ∀ v ∈ F, (s.level v).val ≤ γ) :
    prescribedNorm s (truncatedTree s F x hF ξ) ≤
      prescribedNorm s (treeInclusion s hξγ x) := by
  classical
  unfold prescribedNorm
  split_ifs with hξ
  · apply (norm_discreteC0_le_iff _ (norm_nonneg _)).2
    intro u
    rw [leafRepresentative_eval]
    change ‖s.truncateLeaves F x.val u‖ ≤ _
    rw [s.truncateLeaves_apply]
    split_ifs
    · have he : x.val u = leafRepresentative s (treeInclusion s hξγ x) u :=
        (leafRepresentative_eval s (treeInclusion s hξγ x) u).symm
      rw [he]
      exact norm_discreteC0_apply_le _ u
    · simpa only [norm_zero] using norm_nonneg (leafRepresentative s (treeInclusion s hξγ x))
  · exact max_le_max (norm_rowRepresentative_truncated_le s hξγ hξ F x hF)
      (norm_crossingRepresentative_truncated_le s hξγ hξ F x hF)

/-- The top norm is controlled by the input norm under the exact strict-level antecedent. -/
theorem prescribedNorm_truncated_top_le {γ : Ordinal} (hγ : 0 < γ) (hγα : γ ≤ α.val)
    (F : Finset (s.Node α)) (x : treeSpace s (Z := Z) (α := α) γ)
    (hF : ∀ v ∈ F, (s.level v).val < γ) :
    prescribedNorm s (truncatedTree s F x (fun v hv ↦ (hF v hv).le) α.val) ≤
      prescribedNorm s x := by
  classical
  have hα : α.val ≠ 0 := ne_of_gt (hγ.trans_le hγα)
  have hγ' : γ ≠ 0 := ne_of_gt hγ
  rw [prescribedNorm, dif_neg hα]
  apply max_le
  · apply (norm_discreteC0_le_iff _ (prescribedNorm_nonneg s x)).2
    intro u
    apply (convergentRow_norm_le_iff _ _).2
    intro n
    rw [rowRepresentative_apply, rowFunction_nat]
    change ‖row s (s.truncateLeaves F x.val) u.val n‖ ≤ prescribedNorm s x
    by_cases hu : (s.level u.val).val ≤ γ
    · refine (norm_row_truncateLeaves_le s F x.val u.val n).trans ?_
      have he : row s x.val u.val n = rowRepresentative s hγ' x ⟨u.val, hu⟩ n := by
        rw [rowRepresentative_apply, rowFunction_nat]
      rw [he]
      refine ((rowRepresentative s hγ' x ⟨u.val, hu⟩).norm_coe_le_norm n).trans ?_
      have hmax : ‖rowRepresentative s hγ' x‖ ≤ prescribedNorm s x := by
        rw [prescribedNorm, dif_neg hγ']
        exact le_max_left _ _
      exact (norm_discreteC0_apply_le (rowRepresentative s hγ' x) ⟨u.val, hu⟩).trans hmax
    · have hpu : (s.level u.val).val ≠ 0 :=
        ne_of_gt (hγ.trans (lt_of_not_ge hu))
      rw [row_positive s _ u.val hpu n, nodeValue_truncateLeaves]
      split_ifs with hc
      · have hchild : (s.childLevel (s.level u.val) n).val < γ := by
          simpa only [s.level_child] using s.finiteForest_level_lt hF hc
        let p : Crossing s (α := α) γ := ⟨(u.val, n), hchild, lt_of_not_ge hu⟩
        have he : weight n • nodeValue s x.val (s.child u.val hpu n) =
            crossingRepresentative s hγ' x p := by
          rw [crossingRepresentative_eval]
          rfl
        rw [he]
        have hmax : ‖crossingRepresentative s hγ' x‖ ≤ prescribedNorm s x := by
          rw [prescribedNorm, dif_neg hγ']
          exact le_max_right _ _
        exact (norm_discreteC0_apply_le (crossingRepresentative s hγ' x) p).trans hmax
      · simpa only [smul_zero, norm_zero] using prescribedNorm_nonneg s x
  · apply (norm_discreteC0_le_iff _ (prescribedNorm_nonneg s x)).2
    intro p
    exact ((not_lt_of_ge (s.nodeLevel_le_height p.val.1)) p.property.2).elim

end Papers.ComplexityPolishSubgroups20261115.BanachTree
