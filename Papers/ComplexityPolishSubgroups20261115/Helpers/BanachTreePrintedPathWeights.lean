module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachTreeArchitecture
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceInteriorInsertionRows

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.BanachTree

open Set SequenceGroups
open scoped Ordinal

/-- The product of the positive manuscript child indices along a root path.
Ratios of these products give the relative product along a descendant path. -/
def printedPathScale (p : List ℕ) : ℝ := (p.map weight).prod

theorem printedPathScale_append (p q : List ℕ) :
    printedPathScale (p ++ q) = printedPathScale p * printedPathScale q := by
  simp [printedPathScale]

theorem one_le_printedPathScale (p : List ℕ) : 1 ≤ printedPathScale p := by
  induction p with
  | nil => exact le_rfl
  | cons i p ih =>
    change 1 ≤ weight i * printedPathScale p
    have hOne : 1 ≤ weight i := by unfold weight; exact_mod_cast Nat.succ_pos i
    exact one_le_mul_of_one_le_of_one_le hOne ih

theorem printedPathScale_pos (p : List ℕ) : 0 < printedPathScale p :=
  zero_lt_one.trans_le (one_le_printedPathScale p)

theorem printedPathScale_le_of_prefix {p q : List ℕ} (h : p <+: q) :
    printedPathScale p ≤ printedPathScale q := by
  obtain ⟨q', rfl⟩ := h
  rw [printedPathScale_append]
  exact le_mul_of_one_le_right (printedPathScale_pos p).le (one_le_printedPathScale q')

variable (s : CofinalSystem) {α : CountableOrdinal}

theorem printedPathScale_child (u : s.Node α) (hu : (s.level u).val ≠ 0) (j : ℕ) :
    printedPathScale (s.child u hu j).val = printedPathScale u.val * weight j := by
  change printedPathScale (u.val ++ [j]) = _
  rw [printedPathScale_append]
  simp [printedPathScale]

/-- If a prefix is proper, the next coordinate singles out one child through
which the longer valid path passes. -/
theorem printedPrefix_eq_or_child {w u : s.Node α} (h : w.val <+: u.val) :
    u = w ∨ ∃ (hw : (s.level w).val ≠ 0) (j : ℕ), (s.child w hw j).val <+: u.val := by
  obtain ⟨p, hp⟩ := h
  cases p with
  | nil => exact Or.inl (Subtype.ext (by simpa only [List.append_nil] using hp.symm))
  | cons j q =>
    have hv : s.Valid α (w.val ++ j :: q) := hp ▸ u.property
    have hw : (s.level w).val ≠ 0 := ((s.valid_append α w.val (j :: q)).mp hv).2.1
    refine Or.inr ⟨hw, j, q, ?_⟩
    change (w.val ++ [j]) ++ q = u.val
    simpa only [List.append_assoc, List.singleton_append] using hp

/-- Bounded weight restricts a descendant set to finitely many children at
each node. Well-founded induction on rank then proves finiteness of the set. -/
theorem finite_printedPathScale_descendants (w : s.Node α) (R : ℝ) :
    {u : s.Node α | w.val <+: u.val ∧ printedPathScale u.val ≤ R}.Finite := by
  induction w using (s.node_wellFounded α).induction generalizing R with
  | h w ih =>
    by_cases hw : (s.level w).val = 0
    · apply (Set.finite_singleton w).subset
      rintro u ⟨hu, _⟩
      obtain hEq | ⟨hPos, _, _⟩ := printedPrefix_eq_or_child s hu
      · exact hEq
      · exact (hPos hw).elim
    · obtain ⟨M, hM⟩ := exists_nat_ge R
      let D (j : ℕ) := {u : s.Node α |
        (s.child w hw j).val <+: u.val ∧ printedPathScale u.val ≤ R}
      have hFin : (⋃ j ∈ {j : ℕ | j < M}, D j).Finite :=
        (Set.finite_lt_nat M).biUnion fun j _ ↦
          ih (s.child w hw j) (s.child_lt w hw j) R
      apply ((Set.finite_singleton w).union hFin).subset
      rintro u ⟨hu, huR⟩
      obtain hEq | ⟨_, j, hj⟩ := printedPrefix_eq_or_child s hu
      · exact Or.inl hEq
      · apply Or.inr
        refine mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨?_, hj, huR⟩⟩
        have hjR := (printedPathScale_le_of_prefix hj).trans huR
        rw [printedPathScale_child] at hjR
        have hWeight : weight j ≤ R :=
          (le_mul_of_one_le_left (weight_pos j).le (one_le_printedPathScale w.val)).trans hjR
        have hIndex : ((j + 1 : ℕ) : ℝ) ≤ M := hWeight.trans hM
        exact Nat.lt_iff_add_one_le.mpr (by exact_mod_cast hIndex)

end Papers.ComplexityPolishSubgroups20261115.BanachTree
