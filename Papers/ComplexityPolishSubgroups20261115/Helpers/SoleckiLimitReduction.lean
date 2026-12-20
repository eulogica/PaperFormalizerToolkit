module

public import Papers.ComplexityPolishSubgroups20261115.TTheoremCharacterizeSolecki

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Order

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]

/-- Proposition 3.7. At zero and at limits, a Polish subgroup of the next multiplicative
class belongs to the preceding one. The sharp bound is that of its actual Solecki stage. -/
theorem farahSoleckiLimitReduction_checked (H : PolishSubgroup G) (a : CountableOrdinal)
    (ha : a.val = 0 ∨ IsSuccLimit a.val)
    (hH : BorelHierarchy.IsPi G (1 + a.val + 1) (H.subgroup : Set G)) :
    BorelHierarchy.IsPi G (1 + a.val) (H.subgroup : Set G) := by
  have hNotSucc : ¬∃ b : Ordinal.{0}, a.val = b + 1 := by
    rintro ⟨b, hb⟩
    have hlt : b < a.val := hb ▸ lt_add_one b
    rcases ha with hZero | hLimit
    · rw [hZero] at hlt
      exact (not_lt_of_ge bot_le) hlt
    · have h := hLimit.succ_lt hlt
      rw [succ_eq_add_one, ← hb] at h
      exact (lt_irrefl _) h
  have hStage : soleckiStage H a = H := by
    apply PolishSubgroup.eq_of_subgroup_eq
    apply le_antisymm ((theorem_characterize_solecki H a).2.2 ⟨le_rfl, hH⟩)
    exact soleckiStage_contains H a
  have hBound := (soleckiStage_openTrace_and_cumulative H a).2
  rw [hStage] at hBound
  exact (FractionalOrdinal.cumulative_whole_of_not_successor G a hNotSucc _).mp hBound

end Papers.ComplexityPolishSubgroups20261115
