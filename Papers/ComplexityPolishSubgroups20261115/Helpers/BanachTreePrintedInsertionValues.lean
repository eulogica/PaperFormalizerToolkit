module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachTreePrintedPathWeights
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceInteriorInsertionTree

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.BanachTree

open Set Filter Topology SequenceGroups
open scoped Ordinal

noncomputable section

variable (s : CofinalSystem) {α γ : CountableOrdinal}
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  (hγ : 0 < γ.val) (v : s.Node α) (hv : (s.level v).val = γ.val)

/-- The actual branch root directly below the chosen rank-γ node v. -/
abbrev printedInsertionChild (j : ℕ) : s.Node α :=
  s.child v (ne_of_gt (hv.symm ▸ hγ)) j

/-- The subtree below the j-th child of the chosen node. -/
def PrintedBranch (u : s.Node α) (j : ℕ) : Prop :=
  (printedInsertionChild s hγ v hv j).val <+: u.val

private theorem printedBranchFor (u : s.Node α) (j : ℕ) :
    s.InteriorInsertionBranchFor hγ u (s.interiorInsertionChild hγ v hv j) ↔
      PrintedBranch s hγ v hv u j := by
  constructor
  · exact And.right
  · exact fun h ↦ ⟨⟨v, hv, j, rfl⟩, h⟩

theorem printedBranch_unique {u : s.Node α} {j k : ℕ}
    (hj : PrintedBranch s hγ v hv u j) (hk : PrintedBranch s hγ v hv u k) : j = k := by
  have he := s.interiorInsertionBranch_unique hγ
    ((printedBranchFor s hγ v hv u j).mpr hj) ((printedBranchFor s hγ v hv u k).mpr hk)
  exact s.child_index_injective v (ne_of_gt (hv.symm ▸ hγ)) (congrArg Subtype.val he)

theorem printedBranch_child_iff {u : s.Node α} (hu : (s.level u).val ≠ 0)
    (hLow : (s.level u).val < γ.val) (i j : ℕ) :
    PrintedBranch s hγ v hv (s.child u hu i) j ↔ PrintedBranch s hγ v hv u j := by
  exact ((printedBranchFor s hγ v hv _ j).symm.trans
    (s.interiorInsertionBranchFor_child_iff hγ hu hLow i _)).trans
    (printedBranchFor s hγ v hv _ j)

/-- A child of a parent of rank at least γ can meet a selected branch only
at its root, and only when the parent is v. -/
theorem printedBranch_of_high_parent {u : s.Node α} (hu : (s.level u).val ≠ 0)
    (hHigh : γ.val ≤ (s.level u).val) (i j : ℕ) :
    PrintedBranch s hγ v hv (s.child u hu i) j ↔ u = v ∧ i = j := by
  let b := printedInsertionChild s hγ v hv j
  constructor
  · intro hj
    have hp : b.val <+: u.val ++ [i] := hj
    have hLen : u.val.length < b.val.length := by
      by_contra hb
      have hbu : b.val <+: u.val := (List.isPrefix_append_of_length (by omega)).mp hp
      have hBelow : (s.level b).val < γ.val := (s.child_lt v _ j).trans_eq hv
      exact (not_lt_of_ge (hHigh.trans (s.level_le_of_path_prefix hbu))) hBelow
    have hExact : b.val = u.val ++ [i] := by
      apply hp.eq_of_length_le
      simp only [List.length_append, List.length_singleton]
      omega
    change v.val ++ [j] = u.val ++ [i] at hExact
    have hRev := congrArg List.reverse hExact
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.cons.injEq] at hRev
    exact ⟨Subtype.ext (List.reverse_injective hRev.2).symm, hRev.1.symm⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨[], List.append_nil _⟩

/-- Descendant values are divided by the product along the path from the
selected branch root. The quotient of root-path products is the same factor. -/
def printedInsertionValue (t : ℕ → Z) (u : s.Node α) : Z := by
  classical
  exact if h : ∃ j, PrintedBranch s hγ v hv u j then
    (printedPathScale (printedInsertionChild s hγ v hv h.choose).val /
      printedPathScale u.val) • t h.choose
    else 0

theorem printedInsertionValue_of_branch (t : ℕ → Z) {u : s.Node α} {j : ℕ}
    (hj : PrintedBranch s hγ v hv u j) :
    printedInsertionValue s hγ v hv t u =
      (printedPathScale (printedInsertionChild s hγ v hv j).val /
        printedPathScale u.val) • t j := by
  classical
  have h : ∃ j, PrintedBranch s hγ v hv u j := ⟨j, hj⟩
  rw [printedInsertionValue, dif_pos h, printedBranch_unique s hγ v hv h.choose_spec hj]

theorem printedInsertionValue_of_no_branch (t : ℕ → Z) {u : s.Node α}
    (hu : ¬ ∃ j, PrintedBranch s hγ v hv u j) :
    printedInsertionValue s hγ v hv t u = 0 := by
  classical
  rw [printedInsertionValue, dif_neg hu]

theorem printedInsertionValue_branch_root (t : ℕ → Z) (j : ℕ) :
    printedInsertionValue s hγ v hv t (printedInsertionChild s hγ v hv j) = t j := by
  rw [printedInsertionValue_of_branch s hγ v hv t
    (show PrintedBranch s hγ v hv _ j from ⟨[], List.append_nil _⟩),
    div_self (printedPathScale_pos _).ne', one_smul]

theorem printedInsertionValue_child_of_lt (t : ℕ → Z) (u : s.Node α)
    (hu : (s.level u).val ≠ 0) (hLow : (s.level u).val < γ.val) (i : ℕ) :
    weight i • printedInsertionValue s hγ v hv t (s.child u hu i) =
      printedInsertionValue s hγ v hv t u := by
  by_cases h : ∃ j, PrintedBranch s hγ v hv u j
  · obtain ⟨j, hj⟩ := h
    rw [printedInsertionValue_of_branch s hγ v hv t hj,
      printedInsertionValue_of_branch s hγ v hv t
        ((printedBranch_child_iff s hγ v hv hu hLow i j).mpr hj),
      smul_smul, printedPathScale_child s u hu i]
    congr 1
    field_simp [(printedPathScale_pos u.val).ne', (weight_pos i).ne']
  · have hChild : ¬ ∃ j, PrintedBranch s hγ v hv (s.child u hu i) j := by
      rintro ⟨j, hj⟩
      exact h ⟨j, (printedBranch_child_iff s hγ v hv hu hLow i j).mp hj⟩
    rw [printedInsertionValue_of_no_branch s hγ v hv t h,
      printedInsertionValue_of_no_branch s hγ v hv t hChild, smul_zero]

theorem printedInsertionValue_child_of_ge (t : ℕ → Z) (u : s.Node α)
    (hu : (s.level u).val ≠ 0) (hHigh : γ.val ≤ (s.level u).val) (i : ℕ) :
    printedInsertionValue s hγ v hv t (s.child u hu i) = if u = v then t i else 0 := by
  classical
  by_cases h : u = v
  · subst u
    rw [if_pos rfl]
    exact printedInsertionValue_branch_root s hγ v hv t i
  · rw [if_neg h]
    apply printedInsertionValue_of_no_branch
    rintro ⟨j, hj⟩
    exact h ((printedBranch_of_high_parent s hγ v hv hu hHigh i j).mp hj).1

/-- The actual leaf assignment of the printed insertion. -/
def printedInsertionLeaves (t : ℕ → Z) : s.Ambient α Z :=
  fun l ↦ printedInsertionValue s hγ v hv t l.val

theorem nodeValue_printedInsertion_of_lt (t : ℕ → Z) (u : s.Node α)
    (hu : (s.level u).val < γ.val) :
    nodeValue s (printedInsertionLeaves s hγ v hv t) u =
      printedInsertionValue s hγ v hv t u := by
  induction u using (s.node_wellFounded α).induction with
  | h u ih =>
    by_cases hZero : (s.level u).val = 0
    · exact nodeValue_leaf s _ ⟨u, hZero⟩
    · rw [nodeValue_positive s _ _ hZero]
      have hRow : row s (printedInsertionLeaves s hγ v hv t) u =
          fun _ ↦ printedInsertionValue s hγ v hv t u := by
        funext i
        rw [row_positive s _ _ hZero,
          ih (s.child u hZero i) (s.child_lt u hZero i) ((s.child_lt u hZero i).trans hu)]
        exact printedInsertionValue_child_of_lt s hγ v hv t u hZero hu i
      rw [hRow]
      exact tendsto_const_nhds.limUnder_eq

theorem row_printedInsertion_of_lt (t : ℕ → Z) (u : s.Node α)
    (hu : (s.level u).val < γ.val) (i : ℕ) :
    row s (printedInsertionLeaves s hγ v hv t) u i =
      printedInsertionValue s hγ v hv t u := by
  by_cases hZero : (s.level u).val = 0
  · exact row_leaf s _ ⟨u, hZero⟩ i
  · rw [row_positive s _ _ hZero,
      nodeValue_printedInsertion_of_lt s hγ v hv t _ ((s.child_lt u hZero i).trans hu)]
    exact printedInsertionValue_child_of_lt s hγ v hv t u hZero hu i

/-- At rank γ only the chosen node can have a nonzero row, and its finite
coordinates are exactly the manuscript's weighted input. -/
theorem row_printedInsertion_of_eq (t : ℕ → Z) (u : s.Node α)
    (hu : (s.level u).val = γ.val) (i : ℕ) :
    row s (printedInsertionLeaves s hγ v hv t) u i =
      if u = v then weight i • t i else 0 := by
  classical
  have hPos : (s.level u).val ≠ 0 := ne_of_gt (hu.symm ▸ hγ)
  rw [row_positive s _ _ hPos,
    nodeValue_printedInsertion_of_lt s hγ v hv t _ ((s.child_lt u hPos i).trans_eq hu),
    printedInsertionValue_child_of_ge s hγ v hv t u hPos hu.ge]
  split_ifs <;> simp only [smul_zero]

end

end Papers.ComplexityPolishSubgroups20261115.BanachTree
