module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiOpenTraceLimit

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Order
open scoped Ordinal Cardinal

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]

omit [Group G] [IsTopologicalGroup G] in
/-- At a whole ordinal index, cumulative membership always implies the larger uniform
multiplicative bound. At zero and limits the cumulative bound is one level sharper. -/
theorem BorelHierarchy.isPi_of_cumulative_whole (a : CountableOrdinal) {A : Set G}
    (h : FractionalOrdinal.Cumulative G (FractionalOrdinal.whole a) A) :
    BorelHierarchy.IsPi G (1 + a.val + 1) A := by
  by_cases hSucc : ∃ b : Ordinal.{0}, a.val = b + 1
  · exact (FractionalOrdinal.cumulative_whole_of_successor G a hSucc A).mp h
  · let : PseudoMetricSpace G := TopologicalSpace.pseudoMetrizableSpacePseudoMetric G
    exact ((FractionalOrdinal.cumulative_whole_of_not_successor G a hSucc A).mp h).mono
      (zero_lt_one.trans_le le_self_add) (lt_add_one _).le

/-- Simultaneous induction on the actual tower gives its ambient cumulative membership
and the additive trace bound for all intrinsic open sets. -/
theorem soleckiStage_openTrace_and_cumulative (H : PolishSubgroup G) (a : CountableOrdinal) :
    SoleckiStageOpenTrace H a ∧ FractionalOrdinal.Cumulative G (FractionalOrdinal.whole a)
      ((soleckiStage H a).subgroup : Set G) := by
  let P (l : Ordinal.{0}) (h : l < ω₁) :=
    SoleckiStageOpenTrace H ⟨l, h⟩ ∧ FractionalOrdinal.Cumulative G (FractionalOrdinal.whole ⟨l, h⟩)
      ((soleckiStage H ⟨l, h⟩).subgroup : Set G)
  have hZero (h : (0 : Ordinal.{0}) < ω₁) : P 0 h := by
    let zero : CountableOrdinal := ⟨0, h⟩
    have hNotSucc : ¬∃ b : Ordinal.{0}, zero.val = b + 1 := by
      rintro ⟨b, hb⟩
      have hp : (0 : Ordinal.{0}) < b + 1 := (show 0 ≤ b from bot_le).trans_lt (lt_add_one b)
      rw [← hb] at hp
      exact lt_irrefl _ hp
    refine ⟨soleckiStage_zero_openTrace H,
      (FractionalOrdinal.cumulative_whole_of_not_successor G zero hNotSucc _).mpr ?_⟩
    simpa only [zero, add_zero] using soleckiStage_zero_isPi_one H
  have hSucc (b : Ordinal.{0}) (ih : ∀ hb : b < ω₁, P b hb) (h : b + 1 < ω₁) :
      P (b + 1) h := by
    let i : CountableOrdinal := ⟨b, (lt_add_one b).trans h⟩
    let j : CountableOrdinal := ⟨b + 1, h⟩
    obtain ⟨hOpen, hRank⟩ := ih i.property
    have hp := BorelHierarchy.isPi_of_cumulative_whole i hRank
    obtain ⟨hNewOpen, hNewRank⟩ := soleckiStage_succ_ambient_bounds H i hOpen hp
    exact ⟨hNewOpen, (FractionalOrdinal.cumulative_whole_of_successor G j ⟨b, rfl⟩ _).mpr hNewRank⟩
  have hLimit (l : Ordinal.{0}) (hl : IsSuccLimit l)
      (ih : ∀ b < l, ∀ hb : b < ω₁, P b hb) (h : l < ω₁) : P l h := by
    let i : CountableOrdinal := ⟨l, h⟩
    have hNotSucc : ¬∃ b : Ordinal.{0}, i.val = b + 1 := by
      rintro ⟨b, hb⟩
      change l = b + 1 at hb
      have hb' : b < l := hb ▸ lt_add_one b
      have hInc := hl.succ_lt hb'
      rw [succ_eq_add_one, ← hb] at hInc
      exact lt_irrefl _ hInc
    refine ⟨soleckiStage_limit_openTrace H i hl (fun b hb ↦ (ih b.val hb b.property).1),
      (FractionalOrdinal.cumulative_whole_of_not_successor G i hNotSucc _).mpr ?_⟩
    exact soleckiStage_limit_isPi_of_earlier H i hl
      (fun b hb ↦ BorelHierarchy.isPi_of_cumulative_whole b (ih b.val hb b.property).2)
  exact (@Ordinal.limitRecOn (fun l ↦ ∀ h : l < ω₁, P l h) a.val hZero hSucc hLimit) a.property

/-- The actual Solecki subgroup is least both in the manuscript's cumulative class and
in its equivalent ambient multiplicative class, for every countable index. -/
theorem soleckiStage_isLeast_cumulative_and_pi (H : PolishSubgroup G) (a : CountableOrdinal) :
    IsLeast {L : Subgroup G | H.subgroup ≤ L ∧ FractionalOrdinal.Cumulative G
      (FractionalOrdinal.whole a) (L : Set G)} (soleckiStage H a).subgroup ∧
    IsLeast {L : Subgroup G | H.subgroup ≤ L ∧ BorelHierarchy.IsPi G (1 + a.val + 1) (L : Set G)}
      (soleckiStage H a).subgroup :=
  soleckiStage_isLeast_cumulative_and_pi_of_bounds H a (soleckiStage_vaughtOpen H a)
    (soleckiStage_openTrace_and_cumulative H a).2

end Papers.ComplexityPolishSubgroups20261115
