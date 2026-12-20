module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceCofinalConvention
public import Mathlib.Order.Filter.Cofinite

/-!
# Finite crossing fibers of the actual cofinal system

The proof uses only the existing predecessor/cofinal sequence data. It does not
assume finite fibers or add a new choice convention. This is the finite-fiber
input for restriction of the weighted Banach-tree c0 crossing families.
-/

@[expose] public section

set_option autoImplicit false

namespace Papers.ComplexityPolishSubgroups20261115.BanachTree

open Set Filter Topology
open scoped Ordinal
open SequenceGroups

variable (s : CofinalSystem)

/-- Every lower rank is eventually below the actual child ranks. -/
theorem childLevel_eventually_ge (δ : CountableOrdinal) {ξ : Ordinal} (hξ : ξ < δ.val) :
    ∃ N : ℕ, ∀ n ≥ N, ξ ≤ (s.childLevel δ n).val := by
  rcases Ordinal.zero_or_succ_or_isSuccLimit δ.val with hz | hs | hl
  · exact (not_lt_of_ge (hz ▸ zero_le) hξ).elim
  · obtain ⟨β, hβ⟩ := hs
    have hβ' : β + 1 = δ.val := by simpa only [Order.succ_eq_add_one] using hβ
    let b : CountableOrdinal := ⟨β, (lt_add_one β).trans_eq hβ' |>.trans δ.property⟩
    have hδ : δ = CountableOrdinal.succ b := Subtype.ext hβ'.symm
    have hle : ξ ≤ β := by
      rw [← hβ'] at hξ
      exact Order.lt_add_one_iff.mp hξ
    refine ⟨0, fun n _ ↦ ?_⟩
    rw [hδ, s.child_succ]
    exact hle
  · obtain ⟨N, hN⟩ := s.cofinal δ hl ξ hξ
    refine ⟨N, fun n hn ↦ hN.trans ?_⟩
    exact (s.increasing δ hl).monotone hn

/-- The child-index fiber crossing a fixed lower rank is genuinely finite. -/
theorem finite_childLevel_lt (δ : CountableOrdinal) {ξ : Ordinal} (hξ : ξ < δ.val) :
    Set.Finite {n : ℕ | (s.childLevel δ n).val < ξ} := by
  obtain ⟨N, hN⟩ := childLevel_eventually_ge s δ hξ
  refine (Set.finite_lt_nat N).subset fun n hn ↦ ?_
  change n < N
  by_contra h
  exact (not_lt_of_ge (hN n (le_of_not_gt h))) hn

/-- The actual node/child formulation needed for crossing-coordinate restriction. -/
theorem finite_crossing_child_indices {α : CountableOrdinal} (u : s.Node α)
    {ξ : Ordinal} (hξ : ξ < (s.level u).val) :
    Set.Finite {n : ℕ |
      (s.level (s.child u (ne_of_gt (zero_le.trans_lt hξ)) n)).val < ξ} := by
  simpa only [s.level_child] using finite_childLevel_lt s (s.level u) hξ

end Papers.ComplexityPolishSubgroups20261115.BanachTree
