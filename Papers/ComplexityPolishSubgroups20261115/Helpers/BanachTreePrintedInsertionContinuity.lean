module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachTreePrintedInsertionMembership
public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachC0Target

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.BanachTree

open Set Filter Topology TopologicalSpace SequenceGroups
open scoped Ordinal ZeroAtInfty BigOperators NNReal

noncomputable section

variable (s : CofinalSystem) {α γ : CountableOrdinal}
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  (hγ : 0 < γ.val) (v : s.Node α) (hv : (s.level v).val = γ.val)

omit [NormedSpace ℝ Z] in
theorem printedC0Tendsto (t : C₀(ℕ, Z)) : Tendsto (fun i ↦ t i) cofinite (𝓝 0) := by
  simpa only [Filter.cocompact_eq_cofinite] using zero_at_infty t

omit [NormedSpace ℝ Z] in
theorem norm_printedC0_apply_le (t : C₀(ℕ, Z)) (i : ℕ) : ‖t i‖ ≤ ‖t‖ :=
  t.toBCF.norm_coe_le_norm i

/-- Insertion into an actual lower stage, through the literal leaf carrier. -/
def printedInsertionStage (δ : {δ : Ordinal // δ < γ.val}) (t : C₀(ℕ, Z)) :
    treeSpace s (Z := Z) (α := α) δ.val :=
  beforeInclusion s δ (printedInsertionBefore s hγ v hv t (printedC0Tendsto t))

theorem norm_printedInsertionValue_le (t : C₀(ℕ, Z)) (u : s.Node α) :
    ‖printedInsertionValue s hγ v hv t u‖ ≤ ‖t‖ := by
  by_cases hu : ∃ j, PrintedBranch s hγ v hv u j
  · obtain ⟨j, hj⟩ := hu
    exact (norm_printedInsertionValue_of_branch_le s hγ v hv t hj).trans
      (norm_printedC0_apply_le t j)
  · rw [printedInsertionValue_of_no_branch s hγ v hv t hu, norm_zero]
    exact norm_nonneg _

/-- A common bound for the c₀ norm and the crossing coordinates with parent `v`
bounds the norm in the actual lower stage. -/
theorem printedInsertionStage_norm_le (δ : {δ : Ordinal // δ < γ.val}) (t : C₀(ℕ, Z))
    {R : ℝ} (hT : ‖t‖ ≤ R)
    (hW : ∀ i, (s.childLevel (s.level v) i).val < δ.val → (weight i) * ‖t i‖ ≤ R) :
    prescribedNorm s (printedInsertionStage s hγ v hv δ t) ≤ R := by
  let x := printedInsertionStage s hγ v hv δ t
  have hR : 0 ≤ R := (norm_nonneg _).trans hT
  change prescribedNorm s x ≤ _
  by_cases hZero : δ.val = 0
  · rw [prescribedNorm, dif_pos hZero]
    apply (norm_discreteC0_le_iff (leafRepresentative s x) hR).mpr
    intro l
    change ‖leafRepresentative s x l‖ ≤ _
    rw [leafRepresentative_eval]
    exact (norm_printedInsertionValue_le s hγ v hv t l.val).trans hT
  · rw [prescribedNorm, dif_neg hZero]
    apply max_le_iff.mpr
    constructor
    · apply (norm_discreteC0_le_iff (rowRepresentative s hZero x) hR).mpr
      intro u
      apply (convergentRow_norm_le_iff (rowRepresentative s hZero x u) _).mpr
      intro j
      rw [rowRepresentative_apply, rowFunction_nat]
      change ‖row s (printedInsertionLeaves s hγ v hv t) u.val j‖ ≤ _
      rw [row_printedInsertion_of_lt s hγ v hv t u.val (u.property.trans_lt δ.property)]
      exact (norm_printedInsertionValue_le s hγ v hv t u.val).trans hT
    · apply (norm_discreteC0_le_iff (crossingRepresentative s hZero x) hR).mpr
      intro p
      change ‖crossingRepresentative s hZero x p‖ ≤ _
      rw [crossingRepresentative_eval]
      change ‖crossingValue s (printedInsertionLeaves s hγ v hv t) p‖ ≤ _
      rw [crossingValue_printedInsertion s hγ v hv t δ.property.le]
      by_cases hParent : (s.level p.val.1).val < γ.val
      · rw [if_pos hParent]
        exact (norm_printedInsertionValue_le s hγ v hv t _).trans hT
      · rw [if_neg hParent]
        by_cases hEq : p.val.1 = v
        · rw [if_pos hEq, norm_smul, Real.norm_of_nonneg (weight_pos _).le]
          exact hW p.val.2 (by simpa only [hEq] using p.property.1)
        · rw [if_neg hEq, norm_zero]
          exact hR

/-- The printed bound uses the maximum of the c₀ norm and the finite maximum of
the crossing norms at `v`. The finite maximum of the empty family is zero. -/
theorem printedInsertionStage_norm_le_max (δ : {δ : Ordinal // δ < γ.val}) (t : C₀(ℕ, Z)) :
    let D := (finite_childLevel_lt s (s.level v) (δ.property.trans_eq hv.symm)).toFinset
    let b (i : ℕ) : ℝ≥0 := ⟨weight i * ‖t i‖, mul_nonneg (weight_pos i).le (norm_nonneg _)⟩
    prescribedNorm s (printedInsertionStage s hγ v hv δ t) ≤ max ‖t‖ (↑(D.sup b) : ℝ) := by
  intro D b
  apply printedInsertionStage_norm_le s hγ v hv δ t (le_max_left _ _)
  intro i hi
  apply le_max_of_le_right
  have hiD : i ∈ D := (finite_childLevel_lt s (s.level v)
    (δ.property.trans_eq hv.symm)).mem_toFinset.mpr hi
  exact_mod_cast Finset.le_sup (f := b) hiD

/-- The finitely many crossing weights at `v` give a linear norm bound in each
actual earlier stage. -/
theorem exists_printedInsertion_stage_bound (δ : {δ : Ordinal // δ < γ.val}) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t : C₀(ℕ, Z),
      prescribedNorm s (printedInsertionStage s hγ v hv δ t) ≤ C * ‖t‖ := by
  classical
  let hD := finite_childLevel_lt s (s.level v) (δ.property.trans_eq hv.symm)
  let D := hD.toFinset
  let C : ℝ := 1 + ∑ k ∈ D, weight k
  have hC : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ (weight_pos i).le)
  refine ⟨C, hC, fun t ↦ printedInsertionStage_norm_le s hγ v hv δ t ?_ ?_⟩
  · exact le_mul_of_one_le_left (norm_nonneg _) hC
  · intro i hi
    have hWeight : weight i ≤ C :=
      (Finset.single_le_sum (fun j _ ↦ (weight_pos j).le) (hD.mem_toFinset.mpr hi)).trans
        (le_add_of_nonneg_left zero_le_one)
    exact mul_le_mul hWeight (norm_printedC0_apply_le t _) (norm_nonneg _) (zero_le_one.trans hC)

theorem printedInsertionValue_add (x y : C₀(ℕ, Z)) (u : s.Node α) :
    printedInsertionValue s hγ v hv (x + y) u =
      printedInsertionValue s hγ v hv x u + printedInsertionValue s hγ v hv y u := by
  by_cases h : ∃ j, PrintedBranch s hγ v hv u j
  · obtain ⟨j, hj⟩ := h
    rw [printedInsertionValue_of_branch s hγ v hv _ hj,
      printedInsertionValue_of_branch s hγ v hv _ hj,
      printedInsertionValue_of_branch s hγ v hv _ hj]
    exact smul_add _ _ _
  · rw [printedInsertionValue_of_no_branch s hγ v hv _ h,
      printedInsertionValue_of_no_branch s hγ v hv _ h,
      printedInsertionValue_of_no_branch s hγ v hv _ h, add_zero]

theorem printedInsertionValue_smul (c : ℝ) (x : C₀(ℕ, Z)) (u : s.Node α) :
    printedInsertionValue s hγ v hv (c • x) u =
      c • printedInsertionValue s hγ v hv x u := by
  by_cases h : ∃ j, PrintedBranch s hγ v hv u j
  · obtain ⟨j, hj⟩ := h
    rw [printedInsertionValue_of_branch s hγ v hv _ hj,
      printedInsertionValue_of_branch s hγ v hv _ hj]
    exact smul_comm _ _ _
  · rw [printedInsertionValue_of_no_branch s hγ v hv _ h,
      printedInsertionValue_of_no_branch s hγ v hv _ h, smul_zero]

/-- The insertion is linear for the actual earlier-stage normed presentation. -/
def printedInsertionStageLinear (δ : {δ : Ordinal // δ < γ.val}) :
    letI := allStageNormedAddCommGroup s (Z := Z) (α := α) δ.val
    letI := allStageNormedSpace s (Z := Z) (α := α) δ.val
    C₀(ℕ, Z) →ₗ[ℝ] treeSpace s (Z := Z) (α := α) δ.val := by
  letI := allStageNormedAddCommGroup s (Z := Z) (α := α) δ.val
  letI := allStageNormedSpace s (Z := Z) (α := α) δ.val
  refine ⟨⟨printedInsertionStage s hγ v hv δ, ?_⟩, ?_⟩
  · intro x y
    apply Subtype.ext
    rw [allStage_add_val s δ.val]
    exact funext fun l ↦ printedInsertionValue_add s hγ v hv x y l.val
  · intro c x
    apply Subtype.ext
    rw [allStage_smul_val s δ.val]
    exact funext fun l ↦ printedInsertionValue_smul s hγ v hv c x l.val

theorem continuous_printedInsertionStage (δ : {δ : Ordinal // δ < γ.val}) :
    @Continuous (C₀(ℕ, Z)) (treeSpace s (Z := Z) (α := α) δ.val) inferInstance
      (treeTopology s δ.val) (printedInsertionStage s hγ v hv δ) := by
  let N := allStageNormedAddCommGroup s (Z := Z) (α := α) δ.val
  let : NormedAddCommGroup (treeSpace s (Z := Z) (α := α) δ.val) := N
  let : NormedSpace ℝ (treeSpace s (Z := Z) (α := α) δ.val) := allStageNormedSpace s δ.val
  let : TopologicalSpace (treeSpace s (Z := Z) (α := α) δ.val) :=
    N.toMetricSpace.toUniformSpace.toTopologicalSpace
  obtain ⟨C, _, hC⟩ := exists_printedInsertion_stage_bound (Z := Z) s hγ v hv δ
  let L := printedInsertionStageLinear (Z := Z) s hγ v hv δ
  have hNorm (t : C₀(ℕ, Z)) : ‖L t‖ ≤ C * ‖t‖ := by
    change ‖printedInsertionStage s hγ v hv δ t‖ ≤ _
    rw [allStage_norm s]
    exact hC t
  rw [← allStage_topology s (Z := Z) (α := α) δ.val]
  exact (L.mkContinuous C hNorm).continuous

/-- The insertion is continuous into the actual projective predecessor
topology by the earlier-stage estimates. -/
theorem continuous_printedInsertionBefore :
    @Continuous (C₀(ℕ, Z)) (beforeSpace s (Z := Z) (α := α) γ.val) inferInstance
      (beforeTopology s γ.val)
      (fun t ↦ printedInsertionBefore s hγ v hv t (printedC0Tendsto t)) := by
  apply continuous_iff_coinduced_le.2
  unfold beforeTopology
  apply le_iInf
  intro δ
  apply continuous_iff_coinduced_le.1
  apply continuous_induced_rng.2
  exact continuous_printedInsertionStage s hγ v hv δ

end

end Papers.ComplexityPolishSubgroups20261115.BanachTree
