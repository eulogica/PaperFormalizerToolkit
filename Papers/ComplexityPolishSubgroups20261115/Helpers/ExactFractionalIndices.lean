module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.BorelIndexCharacterization
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiConsequences

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115

open Set
open scoped Ordinal

namespace BorelHierarchy

variable {X : Type*} [PseudoMetricSpace X]

theorem IsSigma.inter_of_pos {α : Ordinal.{0}} {A B : Set X} (hα : 0 < α)
    (hA : IsSigma X α A) (hB : IsSigma X α B) : IsSigma X α (A ∩ B) := by
  by_cases hOne : α = 1
  · subst α
    exact IsSigma.openSet ((isSigma_one_iff X).mp hA |>.inter ((isSigma_one_iff X).mp hB))
  have hOneLt := lt_of_le_of_ne (Order.one_le_iff_ne_zero.mpr (ne_of_gt hα)) (Ne.symm hOne)
  obtain ⟨F, p, hF, rfl⟩ := hA.exists_iUnion_lowerPi hOneLt
  obtain ⟨D, q, hD, rfl⟩ := hB.exists_iUnion_lowerPi hOneLt
  have hInter : ((⋃ i, F i) ∩ ⋃ j, D j) = ⋃ i : ℕ × ℕ, F i.1 ∩ D i.2 := by
    ext x
    simp only [mem_inter_iff, mem_iUnion, Prod.exists]
    exact ⟨fun ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ ↦ ⟨i, j, hi, hj⟩,
      fun ⟨i, j, hi, hj⟩ ↦ ⟨⟨i, hi⟩, ⟨j, hj⟩⟩⟩
  rw [hInter]
  refine IsSigma.iUnion_lowerPi hα (fun i : ℕ × ℕ ↦ F i.1 ∩ D i.2)
    (fun i ↦ max (p i.1) (q i.2)) (fun i ↦ ?_)
  obtain ⟨hp, hpLt, hpF⟩ := hF i.1
  obtain ⟨hq, hqLt, hqD⟩ := hD i.2
  have hMax := hp.trans_le (le_max_left (p i.1) (q i.2))
  exact ⟨hMax, max_lt hpLt hqLt,
    IsPi.inter_of_pos hMax (hpF.mono hp (le_max_left _ _)) (hqD.mono hq (le_max_right _ _))⟩

theorem IsDifferencePi.to_sigma_succ {α : Ordinal.{0}}
    {A : Set X} (hα : 0 < α) (hA : IsDifferencePi X α A) : IsSigma X (α + 1) A := by
  obtain ⟨B, C, hB, hC, rfl⟩ := hA
  rw [sdiff_eq]
  exact IsSigma.inter_of_pos (hα.trans (lt_add_one α)) (IsPi.to_sigma_succ hα hB)
    (IsSigma.mono hC hα (le_of_lt (lt_add_one α)))

end BorelHierarchy

namespace FractionalOrdinal

open BorelHierarchy

variable {X : Type*} [PseudoMetricSpace X]

/-- The multiplicative pointclass level at the integral index. -/
noncomputable def wholeRank (a : CountableOrdinal) : Ordinal.{0} := by
  classical
  exact if ∃ b : Ordinal.{0}, a.val = b + 1 then successorRank a.val else 1 + a.val

private theorem base_lt_of_lt_whole {η : FractionalOrdinal} {a : CountableOrdinal}
    (hη : η < whole a) : (base η).val < a.val := by
  rcases lt_iff.mp hη with h | ⟨_, h⟩
  · exact h
  · exact (not_lt_of_ge (show (0 : Fin 4) ≤ tag η from bot_le) h).elim

theorem cumulative_before_whole_isSigma {η : FractionalOrdinal} (a : CountableOrdinal)
    (hη : η < whole a) {A : Set X} (hA : Cumulative X η A) : IsSigma X (wholeRank a) A := by
  have hBase := base_lt_of_lt_whole hη
  have hSigma := IsDifferencePi.to_sigma_succ (successorRank_pos (base η).val)
    (cumulative_to_difference_pi_at_rank η A hA)
  have hpos := (successorRank_pos (base η).val).trans (lt_add_one _)
  by_cases hsucc : ∃ b : Ordinal.{0}, a.val = b + 1
  · rw [wholeRank, if_pos hsucc]
    exact hSigma.mono hpos (successorRank_step hBase)
  · rw [wholeRank, if_neg hsucc]
    exact hSigma.mono hpos (successorRank_step_to_regular hBase hsucc)

/-- The least index equals any attained index whose strictly earlier classes fail. -/
theorem borelIndex_eq_of_cumulative_without_earlier [MeasurableSpace X] [BorelSpace X]
    {A : Set X} (hBorel : MeasurableSet A) (ξ : FractionalOrdinal) (hξ : Cumulative X ξ A)
    (hEarlier : ∀ η < ξ, ¬ Cumulative X η A) : borelIndex X A hBorel = ξ := by
  refine (borelIndex_le_of_cumulative X A hBorel hξ).antisymm (le_of_not_gt ?_)
  intro hlt
  exact hEarlier _ hlt (cumulative_borelIndex X A hBorel)

/-- An exact multiplicative class of an integral rank has that least index. -/
theorem borelIndex_eq_whole_of_exact_pi [MeasurableSpace X] [BorelSpace X] {A : Set X}
    (hBorel : MeasurableSet A) (a : CountableOrdinal)
    (hPi : IsPi X (wholeRank a) A) (hNonSigma : ¬ IsSigma X (wholeRank a) A) :
    borelIndex X A hBorel = whole a := by
  refine borelIndex_eq_of_cumulative_without_earlier hBorel _ ?_
    (fun η hη hCum ↦ hNonSigma (cumulative_before_whole_isSigma a hη hCum))
  by_cases hsucc : ∃ b : Ordinal.{0}, a.val = b + 1
  · exact (cumulative_whole_of_successor X a hsucc A).mpr (by
      simpa [wholeRank, hsucc, successorRank] using hPi)
  · exact (cumulative_whole_of_not_successor X a hsucc A).mpr (by
      simpa [wholeRank, hsucc] using hPi)

/-- Before a successor-base half step, every cumulative class is in the dual difference class. -/
theorem cumulative_before_successor_half_isDualDifference {η : FractionalOrdinal} (a : CountableOrdinal)
    (hsucc : ∃ b : Ordinal.{0}, a.val = b + 1) (hη : η < half a) {A : Set X}
    (hA : Cumulative X η A) : IsDifferencePi X (successorRank a.val) Aᶜ := by
  have hLower : η ≤ lower a hsucc := by
    rcases lt_iff.mp hη with h | ⟨hb, ht⟩
    · exact (show η < lower a hsucc from lt_iff.mpr (Or.inl h)).le
    · have ht' : tag η ≤ (1 : Fin 4) := by
        have : tag η < (2 : Fin 4) := ht
        omega
      have hb' : base η = base (lower a hsucc) := hb
      rcases lt_or_eq_of_le ht' with htLt | htEq
      · exact (lt_iff.mpr (Or.inr ⟨hb', htLt⟩)).le
      · exact (eq_of_base_tag_eq hb' htEq).le
  rcases (cumulative_lower X a hsucc A).mp (cumulative_mono hA hLower) with hPi | hSigma
  · have hc : IsSigma X (successorRank a.val) Aᶜ := hPi
    exact IsSigma.toDifferencePi (successorRank_pos _) hc
  · have hc : IsPi X (successorRank a.val) Aᶜ := by
      simpa only [IsPi, compl_compl, successorRank] using hSigma
    exact IsPi.toDifferencePi (successorRank_pos _) hc

theorem borelIndex_eq_half_of_exact_successor_difference [MeasurableSpace X] [BorelSpace X]
    {A : Set X} (hBorel : MeasurableSet A) (a : CountableOrdinal)
    (hsucc : ∃ b : Ordinal.{0}, a.val = b + 1) (hDiff : IsDifferencePi X (successorRank a.val) A)
    (hNonDual : ¬ IsDifferencePi X (successorRank a.val) Aᶜ) :
    borelIndex X A hBorel = half a := by
  refine borelIndex_eq_of_cumulative_without_earlier hBorel _ ?_ (fun η hη hCum ↦ ?_)
  · simpa [Cumulative, HasSuccessorBase, hsucc, successorRank] using hDiff
  · exact hNonDual (cumulative_before_successor_half_isDualDifference a hsucc hη hCum)

theorem cumulative_before_nonsuccessor_half_isPi {η : FractionalOrdinal} (a : CountableOrdinal)
    (hNo : ¬ ∃ b : Ordinal.{0}, a.val = b + 1) (hη : η < half a) {A : Set X}
    (hA : Cumulative X η A) : IsPi X (1 + a.val) A := by
  have hWhole : η ≤ whole a := by
    rcases lt_iff.mp hη with h | ⟨hb, ht⟩
    · exact (show η < whole a from lt_iff.mpr (Or.inl h)).le
    · have ht' : tag η < (2 : Fin 4) := ht
      have htZero : tag η = 0 := by
        have hOne : tag η ≠ 1 := by
          intro htOne
          exact hNo (by simpa only [hb, base_half] using lower_base_is_successor η htOne)
        omega
      have hb' : base η = base (whole a) := hb
      exact (eq_of_base_tag_eq hb' htZero).le
  exact (cumulative_whole_of_not_successor X a hNo A).mp (cumulative_mono hA hWhole)

theorem borelIndex_eq_half_of_exact_nonsuccessor_sigma [MeasurableSpace X] [BorelSpace X]
    {A : Set X} (hBorel : MeasurableSet A) (a : CountableOrdinal)
    (hNo : ¬ ∃ b : Ordinal.{0}, a.val = b + 1) (hSigma : IsSigma X (successorRank a.val) A)
    (hNonPi : ¬ IsPi X (successorRank a.val) A) : borelIndex X A hBorel = half a := by
  refine borelIndex_eq_of_cumulative_without_earlier hBorel _
    ((cumulative_half_of_not_successor X a hNo A).mpr hSigma) (fun η hη hCum ↦ ?_)
  apply hNonPi
  have hPi := cumulative_before_nonsuccessor_half_isPi a hNo hη hCum
  have hpos : (0 : Ordinal.{0}) < 1 + a.val := zero_lt_one.trans_le le_self_add
  exact hPi.mono hpos le_self_add

theorem borelIndex_eq_whole_of_nonsuccessor_pi_and_no_lower_pi [MeasurableSpace X] [BorelSpace X]
    {A : Set X} (hBorel : MeasurableSet A) (a : CountableOrdinal)
    (hNo : ¬ ∃ b : Ordinal.{0}, a.val = b + 1) (hPi : IsPi X (1 + a.val) A)
    (hEarlier : ∀ b : Ordinal.{0}, 0 < b → b < 1 + a.val → ¬ IsPi X b A) :
    borelIndex X A hBorel = whole a := by
  refine borelIndex_eq_of_cumulative_without_earlier hBorel _
    ((cumulative_whole_of_not_successor X a hNo A).mpr hPi) (fun η hη hCum ↦ ?_)
  have hlt := base_lt_of_lt_whole hη
  have hStep {b : Ordinal.{0}} (hb : b < a.val) : b + 1 < a.val :=
    lt_of_le_of_ne (Order.add_one_le_of_lt hb) (fun h ↦ hNo ⟨b, h.symm⟩)
  have hLtRank : successorRank (base η).val + 1 < 1 + a.val := by
    have h := (add_lt_add_iff_left (1 : Ordinal.{0})).mpr (hStep (hStep hlt))
    simpa [successorRank, add_assoc] using h
  exact hEarlier _ ((successorRank_pos _).trans (lt_add_one _)) hLtRank
    (cumulative_to_pi_after_successor η A hCum)

end FractionalOrdinal
end Papers.ComplexityPolishSubgroups20261115
