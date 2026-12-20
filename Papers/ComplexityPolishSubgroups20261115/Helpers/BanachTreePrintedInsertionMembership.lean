module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachTreePrintedInsertionValues
public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachTreeRelativePiThreeUpper
public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachTreeTruncationMembership

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.BanachTree

open Set Filter Topology SequenceGroups
open scoped Ordinal OnePoint

noncomputable section

variable (s : CofinalSystem) {α γ : CountableOrdinal}
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  (hγ : 0 < γ.val) (v : s.Node α) (hv : (s.level v).val = γ.val)

theorem norm_printedInsertionValue_of_branch_le (t : ℕ → Z) {u : s.Node α} {j : ℕ}
    (hj : PrintedBranch s hγ v hv u j) :
    ‖printedInsertionValue s hγ v hv t u‖ ≤ ‖t j‖ := by
  rw [printedInsertionValue_of_branch s hγ v hv t hj, norm_smul,
    Real.norm_of_nonneg (div_nonneg (printedPathScale_pos _).le (printedPathScale_pos _).le)]
  apply mul_le_of_le_one_left (norm_nonneg _)
  exact (div_le_one (printedPathScale_pos _)).mpr (printedPathScale_le_of_prefix hj)

/-- The printed values form a genuine c₀ family on all nodes. Finitely many
input values can exceed a threshold, and in every such branch only finitely
many paths have weight small enough to do so. -/
theorem printedInsertionValue_hasC0Representative (t : ℕ → Z)
    (ht : Tendsto t cofinite (𝓝 0)) :
    HasC0Representative (printedInsertionValue s hγ v hv t) := by
  apply (hasC0Representative_iff_tendsto_cofinite _).mpr
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hBad : {j : ℕ | ¬ ‖t j‖ < ε}.Finite := by
    apply eventually_cofinite.mp
    simpa only [dist_zero_right] using Metric.tendsto_nhds.mp ht ε hε
  let D (j : ℕ) := {u : s.Node α |
    (printedInsertionChild s hγ v hv j).val <+: u.val ∧
      printedPathScale u.val ≤
        printedPathScale (printedInsertionChild s hγ v hv j).val * ‖t j‖ / ε}
  have hFinite : (⋃ j ∈ {j : ℕ | ¬ ‖t j‖ < ε}, D j).Finite :=
    hBad.biUnion fun j _ ↦ finite_printedPathScale_descendants s
      (printedInsertionChild s hγ v hv j) _
  apply eventually_cofinite.mpr
  apply hFinite.subset
  intro u hu
  change ¬ dist (printedInsertionValue s hγ v hv t u) 0 < ε at hu
  rw [dist_zero_right] at hu
  have hGe := le_of_not_gt hu
  by_cases h : ∃ j, PrintedBranch s hγ v hv u j
  · obtain ⟨j, hj⟩ := h
    refine mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨?_, hj, ?_⟩⟩
    · exact not_lt_of_ge (hGe.trans (norm_printedInsertionValue_of_branch_le s hγ v hv t hj))
    · rw [printedInsertionValue_of_branch s hγ v hv t hj, norm_smul,
        Real.norm_of_nonneg (div_nonneg (printedPathScale_pos _).le (printedPathScale_pos _).le)]
        at hGe
      rw [div_mul_eq_mul_div] at hGe
      exact (le_div_iff₀ hε).mpr (by
        rw [mul_comm]
        exact (le_div_iff₀ (printedPathScale_pos u.val)).mp hGe)
  · rw [printedInsertionValue_of_no_branch s hγ v hv t h, norm_zero] at hGe
    exact (not_le_of_gt hε hGe).elim

theorem finite_printedCrossingParent_fiber (δ : Ordinal) (u : s.Node α) :
    Set.Finite ((fun p : Crossing s (α := α) δ ↦ p.val.1) ⁻¹' {u}) := by
  classical
  let E := (fun p : Crossing s (α := α) δ ↦ p.val.1) ⁻¹' {u}
  have hp (p : E) : p.val.val.1 = u := Set.mem_singleton_iff.mp p.property
  by_cases hu : δ < (s.level u).val
  · let J := {n : ℕ // (s.childLevel (s.level u) n).val < δ}
    have : Finite J := (finite_childLevel_lt s (s.level u) hu).to_subtype
    let j : E → J := fun p ↦ ⟨p.val.val.2, by simpa only [hp p] using p.val.property.1⟩
    have : Finite E := Finite.of_injective j fun p q h ↦
      Subtype.ext (Subtype.ext (Prod.ext ((hp p).trans (hp q).symm) (congrArg Subtype.val h)))
    exact Set.finite_coe_iff.mp this
  · have : IsEmpty E := ⟨fun p ↦ hu (by simpa only [hp p] using p.val.property.2)⟩
    exact Set.finite_coe_iff.mp (inferInstance : Finite E)

/-- The only crossing coordinates at levels at most γ that can fail the
constant-row bound are the finitely many with parent v. -/
theorem crossingValue_printedInsertion (t : ℕ → Z) {δ : Ordinal} (hδ : δ ≤ γ.val)
    (p : Crossing s (α := α) δ) :
    crossingValue s (printedInsertionLeaves s hγ v hv t) p =
      if (s.level p.val.1).val < γ.val then printedInsertionValue s hγ v hv t p.val.1
      else if p.val.1 = v then weight p.val.2 • t p.val.2 else 0 := by
  classical
  have hLow : (s.level (s.child p.val.1 (crossing_parent_positive s p) p.val.2)).val < γ.val := by
    simpa only [s.level_child] using p.property.1.trans_le hδ
  unfold crossingValue
  rw [nodeValue_printedInsertion_of_lt s hγ v hv t _ hLow]
  by_cases hP : (s.level p.val.1).val < γ.val
  · rw [if_pos hP]
    exact printedInsertionValue_child_of_lt s hγ v hv t _ _ hP _
  · rw [if_neg hP, printedInsertionValue_child_of_ge s hγ v hv t _ _ (le_of_not_gt hP)]
    split_ifs <;> simp only [smul_zero]

theorem printedInsertion_crossingCondition (t : ℕ → Z) (ht : Tendsto t cofinite (𝓝 0))
    {δ : Ordinal} (hδ : δ ≤ γ.val) :
    CrossingCondition s δ (printedInsertionLeaves s hγ v hv t) := by
  classical
  let g (p : Crossing s (α := α) δ) := printedInsertionValue s hγ v hv t p.val.1
  let B : Set (Crossing s (α := α) δ) := {p | p.val.1 = v}
  have hg : HasC0Representative g :=
    hasC0Representative_of_norm_le_finite_fibers
      (printedInsertionValue_hasC0Representative s hγ v hv t ht) (fun p ↦ p.val.1)
      (finite_printedCrossingParent_fiber s δ) g (fun _ ↦ le_rfl)
  apply hasC0Representative_of_norm_le_except_finite hg _ B
    (finite_printedCrossingParent_fiber s δ v)
  intro p hp
  change p.val.1 ≠ v at hp
  rw [crossingValue_printedInsertion s hγ v hv t hδ p]
  by_cases hP : (s.level p.val.1).val < γ.val
  · rw [if_pos hP]
  · rw [if_neg hP, if_neg hp, norm_zero]
    exact norm_nonneg _

theorem printedInsertion_rowCondition_of_lt (t : ℕ → Z) (ht : Tendsto t cofinite (𝓝 0))
    {δ : Ordinal} (hδ : δ < γ.val) :
    RowCondition s δ (printedInsertionLeaves s hγ v hv t) := by
  let g (u : LevelNode s (α := α) δ) := printedInsertionValue s hγ v hv t u.val
  have hg : HasC0Representative g :=
    hasC0Representative_restrict (printedInsertionValue_hasC0Representative s hγ v hv t ht)
      Subtype.val Subtype.val_injective
  have h := (tendsto_cofinite_zero_iff_printedThresholds g).mp
    ((hasC0Representative_iff_tendsto_cofinite g).mp hg)
  apply (printedRowCondition_iff s _ δ).mpr
  refine ⟨?_, ?_⟩
  · intro u
    refine ⟨g u, ?_⟩
    have hr : row s (printedInsertionLeaves s hγ v hv t) u.val = fun _ ↦ g u :=
      funext (row_printedInsertion_of_lt s hγ v hv t u.val (u.property.trans_lt hδ))
    rw [hr]
    exact tendsto_const_nhds
  · intro m
    obtain ⟨F, hF⟩ := h m
    refine ⟨F, fun u hu j ↦ ?_⟩
    rw [row_printedInsertion_of_lt s hγ v hv t u.val (u.property.trans_lt hδ)]
    exact hF u hu

theorem printedInsertion_mem_beforeCarrier (t : ℕ → Z) (ht : Tendsto t cofinite (𝓝 0)) :
    printedInsertionLeaves s hγ v hv t ∈ beforeCarrier s γ.val := by
  intro δ hδ ξ hξ
  have hLt := hξ.trans_lt hδ
  by_cases hZero : ξ = 0
  · subst ξ
    simp only [CurrentCondition]
    exact hasC0Representative_restrict (printedInsertionValue_hasC0Representative s hγ v hv t ht)
      Subtype.val Subtype.val_injective
  · simpa only [CurrentCondition, if_neg hZero] using
      And.intro (printedInsertion_rowCondition_of_lt s hγ v hv t ht hLt)
        (printedInsertion_crossingCondition s hγ v hv t ht hLt.le)

/-- The insertion as a map into the literal projective predecessor carrier. -/
def printedInsertionBefore (t : ℕ → Z) (ht : Tendsto t cofinite (𝓝 0)) :
    beforeSpace s (Z := Z) (α := α) γ.val :=
  ⟨printedInsertionLeaves s hγ v hv t, printedInsertion_mem_beforeCarrier s hγ v hv t ht⟩

/-- In the current stage only the weighted row at v can fail the defining
conditions, so the inserted point is in that stage precisely when it converges. -/
theorem printedInsertion_mem_treeCarrier_iff (t : ℕ → Z) (ht : Tendsto t cofinite (𝓝 0)) :
    printedInsertionLeaves s hγ v hv t ∈ treeCarrier s γ.val ↔
      ∃ z, Tendsto (fun i ↦ weight i • t i) atTop (𝓝 z) := by
  classical
  rw [mem_treeCarrier_iff, and_iff_right (printedInsertion_mem_beforeCarrier s hγ v hv t ht),
    CurrentCondition, if_neg hγ.ne',
    and_iff_left (printedInsertion_crossingCondition s hγ v hv t ht le_rfl),
    printedRowCondition_iff]
  let v' : LevelNode s (α := α) γ.val := ⟨v, hv.le⟩
  have hV : row s (printedInsertionLeaves s hγ v hv t) v =
      fun i ↦ weight i • t i := by
    funext i
    rw [row_printedInsertion_of_eq s hγ v hv t v hv, if_pos rfl]
  constructor
  · rintro ⟨h, _⟩
    have hRow := h v'
    change ∃ z, Tendsto (row s (printedInsertionLeaves s hγ v hv t) v) atTop (𝓝 z) at hRow
    rwa [hV] at hRow
  · intro h
    refine ⟨?_, ?_⟩
    · intro u
      rcases lt_or_eq_of_le u.property with hu | hu
      · refine ⟨printedInsertionValue s hγ v hv t u.val, ?_⟩
        rw [show row s (printedInsertionLeaves s hγ v hv t) u.val =
          fun _ ↦ printedInsertionValue s hγ v hv t u.val from
            funext (row_printedInsertion_of_lt s hγ v hv t u.val hu)]
        exact tendsto_const_nhds
      · by_cases hEq : u.val = v
        · rwa [hEq, hV]
        · refine ⟨0, ?_⟩
          rw [show row s (printedInsertionLeaves s hγ v hv t) u.val = fun _ ↦ 0 from
            funext (fun i ↦ (row_printedInsertion_of_eq s hγ v hv t u.val hu i).trans
              (if_neg hEq))]
          exact tendsto_const_nhds
    · let g (u : LevelNode s (α := α) γ.val) :=
        printedInsertionValue s hγ v hv t u.val
      have hg : HasC0Representative g :=
        hasC0Representative_restrict (printedInsertionValue_hasC0Representative s hγ v hv t ht)
          Subtype.val Subtype.val_injective
      have hgSmall := (tendsto_cofinite_zero_iff_printedThresholds g).mp
        ((hasC0Representative_iff_tendsto_cofinite g).mp hg)
      intro m
      obtain ⟨F, hF⟩ := hgSmall m
      refine ⟨insert v' F, fun u hu j ↦ ?_⟩
      have hNotF : u ∉ F := fun he ↦ hu (Finset.mem_insert_of_mem he)
      have hNotV : u.val ≠ v := fun he ↦ hu (Finset.mem_insert.mpr (Or.inl (Subtype.ext he)))
      rcases lt_or_eq_of_le u.property with hLow | hTop
      · rw [row_printedInsertion_of_lt s hγ v hv t _ hLow]
        exact hF u hNotF
      · rw [row_printedInsertion_of_eq s hγ v hv t _ hTop, if_neg hNotV, norm_zero]
        unfold printedSmallThreshold
        positivity

end

end Papers.ComplexityPolishSubgroups20261115.BanachTree
