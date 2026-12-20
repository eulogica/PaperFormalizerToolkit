module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachTreeTruncation

/-!
# Actual continuous rows and c0 control for finite-subtree truncation

Rank zero is handled from the leaf c0 space, by constant rows. Higher ranks use
the actual current row family. Finite exceptional families are retained explicitly;
no vanishing or membership conclusion is supplied as a target premise.
-/

@[expose] public section

set_option autoImplicit false

namespace Papers.ComplexityPolishSubgroups20261115.BanachTree

open Set Filter Topology
open scoped OnePoint
open SequenceGroups

/-- A finite set of exceptions does not change a c0 norm-domination argument. -/
theorem hasC0Representative_of_norm_le_except_finite {I V W : Type*}
    [NormedAddCommGroup V] [NormedAddCommGroup W] {g : I → V}
    (hg : HasC0Representative g) (f : I → W) (B : Set I) (hB : B.Finite)
    (hfg : ∀ i ∉ B, ‖f i‖ ≤ ‖g i‖) : HasC0Representative f := by
  apply (hasC0Representative_iff_tendsto_cofinite f).2
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  have he := Metric.tendsto_nhds.1
    ((hasC0Representative_iff_tendsto_cofinite g).1 hg) ε hε
  filter_upwards [he, hB.eventually_cofinite_notMem] with i hi hiB
  have hi' : ‖g i‖ < ε := by simpa only [dist_zero_right] using hi
  simpa only [dist_zero_right] using (hfg i hiB).trans_lt hi'

variable (s : CofinalSystem) {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {α : CountableOrdinal}

/-- Even rank zero has a genuine c0 family of constant continuous rows. -/
theorem rowCondition_of_treeSpace {γ : Ordinal}
    (x : treeSpace s (Z := Z) (α := α) γ) : RowCondition s γ x.val := by
  classical
  by_cases hγ : γ = 0
  · subst γ
    let e : LevelNode s (α := α) 0 → s.Leaf α :=
      fun u ↦ ⟨u.val, le_antisymm u.property zero_le⟩
    have he : Function.Injective e := by
      intro u v h
      exact Subtype.ext (congrArg (fun z : s.Leaf α ↦ z.val) h)
    let g : LevelNode s (α := α) 0 → C(OnePoint ℕ, Z) :=
      fun u ↦ ContinuousMap.const _ (x.val (e u))
    have hx : HasC0Representative x.val :=
      ⟨leafRepresentative s x, leafRepresentative_eval s x⟩
    have hg : HasC0Representative g := by
      apply hasC0Representative_of_norm_le_finite_fibers hx e
        (fun u ↦ Set.Finite.preimage he.injOn (Set.finite_singleton u)) g
      intro u
      apply (ContinuousMap.norm_le (g u) (norm_nonneg _)).2
      intro t
      exact le_rfl
    obtain ⟨f, hf⟩ := hg
    refine ⟨f, fun u t ↦ ?_⟩
    rw [hf u]
    refine OnePoint.rec ?_ (fun n ↦ ?_) t
    · exact (nodeValue_leaf s x.val (e u)).symm
    · exact (row_leaf s x.val (e u) n).symm
  · exact (show RowCondition s γ x.val ∧ CrossingCondition s γ x.val from
      by simpa only [CurrentCondition, if_neg hγ] using x.property γ le_rfl).1

/-- The actual current family, including the constant-row representation at rank zero. -/
noncomputable def allRowsRepresentative {γ : Ordinal}
    (x : treeSpace s (Z := Z) (α := α) γ) :
    DiscreteC0 (LevelNode s (α := α) γ) C(OnePoint ℕ, Z) :=
  (rowCondition_of_treeSpace s x).choose

theorem allRowsRepresentative_apply {γ : Ordinal}
    (x : treeSpace s (Z := Z) (α := α) γ) (u : LevelNode s (α := α) γ)
    (t : OnePoint ℕ) :
    allRowsRepresentative s x u t = rowFunction s x.val u.val t :=
  (rowCondition_of_treeSpace s x).choose_spec u t

/-- Source membership gives the individual row's actual continuity. -/
theorem continuous_rowFunction_of_treeSpace {γ : Ordinal}
    (x : treeSpace s (Z := Z) (α := α) γ) (u : s.Node α)
    (hu : (s.level u).val ≤ γ) : Continuous (rowFunction s x.val u) := by
  have he : (allRowsRepresentative s x ⟨u, hu⟩ : OnePoint ℕ → Z) =
      rowFunction s x.val u := funext (allRowsRepresentative_apply s x ⟨u, hu⟩)
  rw [← he]
  exact (allRowsRepresentative s x ⟨u, hu⟩).continuous

/-- All rows of the truncated assignment converge, including those above the input stage. -/
theorem continuous_rowFunction_truncated {γ : Ordinal} (F : Finset (s.Node α))
    (x : treeSpace s (Z := Z) (α := α) γ)
    (hF : ∀ v ∈ F, (s.level v).val ≤ γ) (u : s.Node α) :
    Continuous (rowFunction s (s.truncateLeaves F x.val) u) := by
  classical
  by_cases hu : u ∈ s.finiteForest F
  · rw [rowFunction_truncateLeaves_of_mem s F x.val u hu]
    exact continuous_rowFunction_of_treeSpace s x u (s.finiteForest_level_le hF hu)
  · exact continuous_rowFunction_truncateLeaves_of_not_mem s F x.val u hu

/-- The genuinely continuous compactified truncated row, not an arbitrary bounded proxy. -/
noncomputable def truncatedRow {γ : Ordinal} (F : Finset (s.Node α))
    (x : treeSpace s (Z := Z) (α := α) γ)
    (hF : ∀ v ∈ F, (s.level v).val ≤ γ) (u : s.Node α) : C(OnePoint ℕ, Z) :=
  ⟨rowFunction s (s.truncateLeaves F x.val) u,
    continuous_rowFunction_truncated s F x hF u⟩

@[simp] theorem truncatedRow_apply {γ : Ordinal} (F : Finset (s.Node α))
    (x : treeSpace s (Z := Z) (α := α) γ)
    (hF : ∀ v ∈ F, (s.level v).val ≤ γ) (u : s.Node α) (t : OnePoint ℕ) :
    truncatedRow s F x hF u t = rowFunction s (s.truncateLeaves F x.val) u t := rfl

/-- Deleting child entries never increases any single finite row-coordinate norm. -/
theorem norm_row_truncateLeaves_le (F : Finset (s.Node α)) (x : s.Ambient α Z)
    (u : s.Node α) (n : ℕ) :
    ‖row s (s.truncateLeaves F x) u n‖ ≤ ‖row s x u n‖ := by
  classical
  by_cases hz : (s.level u).val = 0
  · rw [row_leaf s _ ⟨u, hz⟩ n, row_leaf s x ⟨u, hz⟩ n, s.truncateLeaves_apply]
    split_ifs
    · exact le_rfl
    · simpa only [norm_zero] using norm_nonneg (x ⟨u, hz⟩)
  · rw [row_truncateLeaves s F x u hz n]
    split_ifs
    · exact le_rfl
    · simpa only [norm_zero] using norm_nonneg (row s x u n)

/-- The whole compactified row norm decreases at every node through the input stage. -/
theorem truncatedRow_norm_le {γ : Ordinal} (F : Finset (s.Node α))
    (x : treeSpace s (Z := Z) (α := α) γ)
    (hF : ∀ v ∈ F, (s.level v).val ≤ γ) (u : LevelNode s (α := α) γ) :
    ‖truncatedRow s F x hF u.val‖ ≤ ‖allRowsRepresentative s x u‖ := by
  apply (convergentRow_norm_le_iff _ _).2
  intro n
  change ‖row s (s.truncateLeaves F x.val) u.val n‖ ≤ _
  refine (norm_row_truncateLeaves_le s F x.val u.val n).trans ?_
  rw [← rowFunction_nat, ← allRowsRepresentative_apply s x u n]
  exact (allRowsRepresentative s x u).norm_coe_le_norm n

/-- The finite set of parents of actual edges entering the retained forest. -/
def truncationBoundaryParents (F : Finset (s.Node α)) : Set (s.Node α) :=
  (fun e : s.PositiveEdge (α := α) ↦ e.val.1) '' s.boundaryEdges F

/-- Every outside row away from the finite boundary is identically zero. -/
theorem truncatedRow_eq_zero_of_not_boundary {γ : Ordinal} (F : Finset (s.Node α))
    (x : treeSpace s (Z := Z) (α := α) γ)
    (hF : ∀ v ∈ F, (s.level v).val ≤ γ) (u : s.Node α)
    (hu : u ∉ s.finiteForest F) (hB : u ∉ truncationBoundaryParents s F) :
    truncatedRow s F x hF u = 0 := by
  classical
  apply ContinuousMap.ext
  intro t
  refine OnePoint.rec ?_ (fun n ↦ ?_) t
  · change nodeValue s (s.truncateLeaves F x.val) u = 0
    rw [nodeValue_truncateLeaves, if_neg hu]
  · change row s (s.truncateLeaves F x.val) u n = 0
    by_cases hz : (s.level u).val = 0
    · rw [row_leaf s _ ⟨u, hz⟩ n, s.truncateLeaves_apply, if_neg hu]
    · have hn : s.child u hz n ∉ s.finiteForest F := by
        intro hn
        exact hB ⟨⟨(u, n), hz⟩, ⟨hu, hn⟩, rfl⟩
      rw [row_truncateLeaves s F x.val u hz n, if_neg hn]

/-- Both the retained c0 family and the finite exceptional boundary rows are present. -/
theorem rowCondition_truncated_all {γ : Ordinal} (F : Finset (s.Node α))
    (x : treeSpace s (Z := Z) (α := α) γ)
    (hF : ∀ v ∈ F, (s.level v).val ≤ γ) (ξ : Ordinal) :
    RowCondition s ξ (s.truncateLeaves F x.val) := by
  classical
  let g : LevelNode s (α := α) ξ → C(OnePoint ℕ, Z) := fun u ↦
    if h : (s.level u.val).val ≤ γ then allRowsRepresentative s x ⟨u.val, h⟩ else 0
  have hg : HasC0Representative g := by
    apply hasC0Representative_of_parts (fun u ↦ (s.level u.val).val ≤ γ) g
    · let e : {u : LevelNode s (α := α) ξ // (s.level u.val).val ≤ γ} →
          LevelNode s (α := α) γ := fun u ↦ ⟨u.val.val, u.property⟩
      have he : Function.Injective e := by
        intro u v h
        exact Subtype.ext (Subtype.ext
          (congrArg (fun z : LevelNode s (α := α) γ ↦ z.val) h))
      have heq :
          (fun u : {u : LevelNode s (α := α) ξ // (s.level u.val).val ≤ γ} ↦ g u.val) =
            fun u ↦ allRowsRepresentative s x (e u) := by
        funext u
        dsimp [g, e]
        rw [dif_pos u.property]
      rw [heq]
      exact hasC0Representative_restrict
        (g := fun u : LevelNode s (α := α) γ ↦ allRowsRepresentative s x u)
        ⟨allRowsRepresentative s x, fun _ ↦ rfl⟩ e he
    · have hz :
          (fun u : {u : LevelNode s (α := α) ξ // ¬ (s.level u.val).val ≤ γ} ↦ g u.val) =
            fun _ ↦ 0 := by
        funext u
        dsimp [g]
        rw [dif_neg u.property]
      rw [hz]
      exact ⟨0, fun _ ↦ rfl⟩
  let B : Set (LevelNode s (α := α) ξ) :=
    (fun u ↦ u.val) ⁻¹' truncationBoundaryParents s F
  have hB : B.Finite := Set.Finite.preimage Subtype.val_injective.injOn
    (s.finite_boundaryParents F)
  have ht : HasC0Representative (fun u : LevelNode s (α := α) ξ ↦
      truncatedRow s F x hF u.val) := by
    apply hasC0Representative_of_norm_le_except_finite hg _ B hB
    intro u huB
    by_cases huγ : (s.level u.val).val ≤ γ
    · simpa only [g, dif_pos huγ] using truncatedRow_norm_le s F x hF ⟨u.val, huγ⟩
    · have hu : u.val ∉ s.finiteForest F :=
        fun hu ↦ huγ (s.finiteForest_level_le hF hu)
      have hz := truncatedRow_eq_zero_of_not_boundary s F x hF u.val hu huB
      rw [hz, norm_zero]
      exact norm_nonneg _
  obtain ⟨f, hf⟩ := ht
  refine ⟨f, fun u t ↦ ?_⟩
  rw [hf u]
  rfl

/-- Every individual crossing coordinate is unchanged or deleted. -/
theorem norm_crossingValue_truncateLeaves_le {ξ : Ordinal} (F : Finset (s.Node α))
    (x : s.Ambient α Z) (p : Crossing s (α := α) ξ) :
    ‖crossingValue s (s.truncateLeaves F x) p‖ ≤ ‖crossingValue s x p‖ := by
  classical
  rw [crossingValue, nodeValue_truncateLeaves]
  split_ifs
  · exact le_rfl
  · simpa only [smul_zero, norm_zero] using norm_nonneg (crossingValue s x p)

/-- The independent crossing c0 condition at every stage, including above the input rank. -/
theorem crossingCondition_truncated_all {γ : Ordinal} (F : Finset (s.Node α))
    (x : treeSpace s (Z := Z) (α := α) γ)
    (hF : ∀ v ∈ F, (s.level v).val ≤ γ) (ξ : Ordinal) :
    CrossingCondition s ξ (s.truncateLeaves F x.val) := by
  classical
  by_cases hξ : ξ = 0
  · subst ξ
    have : IsEmpty (Crossing s (α := α) 0) :=
      ⟨fun p ↦ (not_lt_of_ge zero_le) p.property.1⟩
    exact ⟨0, fun p ↦ isEmptyElim p⟩
  by_cases hξγ : ξ ≤ γ
  · have hc : CrossingCondition s ξ x.val :=
      (show RowCondition s ξ x.val ∧ CrossingCondition s ξ x.val from
        by simpa only [CurrentCondition, if_neg hξ] using x.property ξ hξγ).2
    apply hasC0Representative_of_norm_le_finite_fibers hc id
      (fun p ↦ by simpa only [id_eq, preimage_id] using Set.finite_singleton p)
      (crossingValue s (s.truncateLeaves F x.val))
    exact norm_crossingValue_truncateLeaves_le s F x.val
  · let e : Crossing s (α := α) ξ → s.PositiveEdge (α := α) :=
      fun p ↦ ⟨p.val, crossing_parent_positive s p⟩
    have he : Function.Injective e := by
      intro p q h
      exact Subtype.ext (congrArg (fun z : s.PositiveEdge (α := α) ↦ z.val) h)
    let B : Set (Crossing s (α := α) ξ) := e ⁻¹' s.boundaryEdges F
    have hB : B.Finite := Set.Finite.preimage he.injOn (s.finite_boundaryEdges F)
    apply hasC0Representative_of_norm_le_except_finite
      (g := fun _ : Crossing s (α := α) ξ ↦ (0 : Z)) ⟨0, fun _ ↦ rfl⟩
      (crossingValue s (s.truncateLeaves F x.val)) B hB
    intro p hpB
    have hpγ : γ < (s.level p.val.1).val := (lt_of_not_ge hξγ).trans p.property.2
    have hp : p.val.1 ∉ s.finiteForest F :=
      fun hp ↦ (not_le_of_gt hpγ) (s.finiteForest_level_le hF hp)
    have hn : s.edgeChild (e p) ∉ s.finiteForest F := by
      intro hn
      exact hpB ⟨hp, hn⟩
    have hn' : s.child p.val.1 (crossing_parent_positive s p) p.val.2 ∉
        s.finiteForest F := hn
    have hz : crossingValue s (s.truncateLeaves F x.val) p = 0 := by
      rw [crossingValue, nodeValue_truncateLeaves, if_neg hn', smul_zero]
    simp only [hz, norm_zero, le_refl]

/-- The original leaf c0 condition is preserved independently of both positive-stage conditions. -/
theorem leaf_c0_truncateLeaves {γ : Ordinal} (F : Finset (s.Node α))
    (x : treeSpace s (Z := Z) (α := α) γ) :
    HasC0Representative (s.truncateLeaves F x.val) := by
  classical
  apply hasC0Representative_of_norm_le_finite_fibers
    (g := x.val) ⟨leafRepresentative s x, leafRepresentative_eval s x⟩ id
    (fun u ↦ by simpa only [id_eq, preimage_id] using Set.finite_singleton u)
    (s.truncateLeaves F x.val)
  intro u
  change ‖s.truncateLeaves F x.val u‖ ≤ ‖x.val u‖
  rw [s.truncateLeaves_apply]
  split_ifs
  · exact le_rfl
  · simpa only [norm_zero] using norm_nonneg (x.val u)

/-- The actual truncated leaf assignment belongs to every stage, hence in particular X_alpha. -/
theorem truncateLeaves_mem_treeCarrier {γ : Ordinal} (F : Finset (s.Node α))
    (x : treeSpace s (Z := Z) (α := α) γ)
    (hF : ∀ v ∈ F, (s.level v).val ≤ γ) (δ : Ordinal) :
    s.truncateLeaves F x.val ∈ treeCarrier s δ := by
  intro ξ hξ
  by_cases hz : ξ = 0
  · subst ξ
    simpa [CurrentCondition] using leaf_c0_truncateLeaves s F x
  · simpa only [CurrentCondition, if_neg hz] using
      And.intro (rowCondition_truncated_all s F x hF ξ)
        (crossingCondition_truncated_all s F x hF ξ)

end Papers.ComplexityPolishSubgroups20261115.BanachTree
