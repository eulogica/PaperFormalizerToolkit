module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.BorelMonotonicity
public import Mathlib.Tactic.FinCases

/-!
# Actual inclusions between the cumulative fractional Borel classes

This module works from the implemented pointclasses and the paper's actual four-tag index.
It first proves useful same-base class inclusions. Full monotonicity for arbitrary ordered
fractional indices and the Borel-index equivalence remain separate theorems.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set
open scoped Ordinal

universe u

namespace FractionalOrdinal

variable {X : Type u}

/-- Exhaust the four formal tags without identifying them with real fractions. -/
theorem fin4_eq_cases (t : Fin 4) : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by
  fin_cases t <;> simp

/-- A zero-tag index is the integral index at its base. -/
theorem eq_whole_of_tag_zero {ξ : FractionalOrdinal} (hξ : tag ξ = 0) :
    ξ = whole (base ξ) := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · exact hξ

/-- A lower-half tag is the legal lower-half index at its successor base. -/
theorem eq_lower_of_tag_one {ξ : FractionalOrdinal} (hξ : tag ξ = 1) :
    ξ = lower (base ξ) (lower_base_is_successor ξ hξ) := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · exact hξ

/-- A half tag is the half index at its base. -/
theorem eq_half_of_tag_two {ξ : FractionalOrdinal} (hξ : tag ξ = 2) :
    ξ = half (base ξ) := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · exact hξ

/-- The successor pointclass level is always positive. -/
theorem successorRank_pos (α : Ordinal.{0}) : 0 < BorelHierarchy.successorRank α := by
  change 0 < 1 + α + 1
  exact lt_of_le_of_lt bot_le (lt_add_one (1 + α))

/-- Any actual cumulative membership lies in Pi at one level beyond its successor rank. -/
theorem cumulative_to_pi_after_successor [PseudoMetricSpace X] (ξ : FractionalOrdinal)
    (A : Set X) (hξ : Cumulative X ξ A) :
    BorelHierarchy.IsPi X (BorelHierarchy.successorRank (base ξ).val + 1) A := by
  classical
  let σ := base ξ
  let α := σ.val
  have hαpos : 0 < BorelHierarchy.successorRank α := successorRank_pos α
  have hnext : BorelHierarchy.successorRank α ≤ BorelHierarchy.successorRank α + 1 :=
    le_self_add
  by_cases hzero : tag ξ = 0
  · rw [eq_whole_of_tag_zero hzero] at hξ
    by_cases hsucc : HasSuccessorBase ξ
    · have hPi := (cumulative_whole_of_successor X σ hsucc A).mp hξ
      have hPi' : BorelHierarchy.IsPi X (BorelHierarchy.successorRank α) A := by
        simpa [BorelHierarchy.successorRank] using hPi
      exact hPi'.mono hαpos hnext
    · have hNoSucc : ¬∃ β : Ordinal.{0}, σ.val = β + 1 := by
        simpa [HasSuccessorBase] using hsucc
      have hPi := (cumulative_whole_of_not_successor X σ hNoSucc A).mp hξ
      have hRankPos : 0 < 1 + α :=
        zero_lt_one.trans_le (Order.one_le_iff_ne_zero.mpr (by simp))
      have hle : 1 + α ≤ BorelHierarchy.successorRank α + 1 := by
        exact le_self_add.trans hnext
      exact hPi.mono hRankPos hle
  · rcases fin4_eq_cases (tag ξ) with htag | htag | htag | htag
    · exact False.elim (hzero htag)
    · rw [eq_lower_of_tag_one htag] at hξ
      have hsucc := lower_base_is_successor ξ htag
      rcases cumulative_lower X σ hsucc A |>.mp hξ with hPi | hSigma
      · have hPi' : BorelHierarchy.IsPi X (BorelHierarchy.successorRank α) A := by
          simpa [BorelHierarchy.successorRank] using hPi
        exact hPi'.mono hαpos hnext
      · have hSigma' : BorelHierarchy.IsSigma X (BorelHierarchy.successorRank α) A := by
          simpa [BorelHierarchy.successorRank] using hSigma
        exact hSigma'.to_pi_succ hαpos
    · by_cases hsucc : HasSuccessorBase ξ
      · have hBaseSucc : ∃ β : Ordinal.{0}, (base ξ).val = β + 1 := by
          simpa [HasSuccessorBase] using hsucc
        have hDiff : BorelHierarchy.IsDifferencePi X
            (BorelHierarchy.successorRank α) A := by
          simpa [Cumulative, htag, HasSuccessorBase, hBaseSucc, σ, α,
            BorelHierarchy.successorRank] using hξ
        exact hDiff.to_pi_succ hαpos
      · have hNoBaseSucc : ¬∃ β : Ordinal.{0}, (base ξ).val = β + 1 := by
          simpa [HasSuccessorBase] using hsucc
        have hSigma' : BorelHierarchy.IsSigma X (BorelHierarchy.successorRank α) A := by
          simpa [Cumulative, htag, HasSuccessorBase, hNoBaseSucc, σ, α,
            BorelHierarchy.successorRank] using hξ
        exact hSigma'.to_pi_succ hαpos
    · have hDiff : BorelHierarchy.IsDifferencePi X
          (BorelHierarchy.successorRank α) A := by
        simpa [Cumulative, htag, σ, α, BorelHierarchy.successorRank] using hξ
      exact hDiff.to_pi_succ hαpos

/-- Any actual cumulative membership is a first difference of Pi sets at its successor rank. -/
theorem cumulative_to_difference_pi_at_rank [PseudoMetricSpace X] (ξ : FractionalOrdinal)
    (A : Set X) (hξ : Cumulative X ξ A) :
    BorelHierarchy.IsDifferencePi X (BorelHierarchy.successorRank (base ξ).val) A := by
  classical
  let σ := base ξ
  let α := σ.val
  have hαpos : 0 < BorelHierarchy.successorRank α := successorRank_pos α
  have hRank : (1 + α) ≤ BorelHierarchy.successorRank α :=
    le_self_add
  by_cases hzero : tag ξ = 0
  · rw [eq_whole_of_tag_zero hzero] at hξ
    by_cases hsucc : HasSuccessorBase ξ
    · have hPi := (cumulative_whole_of_successor X σ hsucc A).mp hξ
      have hPi' : BorelHierarchy.IsPi X (BorelHierarchy.successorRank α) A := by
        simpa [BorelHierarchy.successorRank] using hPi
      exact hPi'.toDifferencePi hαpos
    · have hNoSucc : ¬∃ β : Ordinal.{0}, σ.val = β + 1 := by
        simpa [HasSuccessorBase] using hsucc
      have hPi := (cumulative_whole_of_not_successor X σ hNoSucc A).mp hξ
      have hRankPos : 0 < 1 + α :=
        zero_lt_one.trans_le (Order.one_le_iff_ne_zero.mpr (by simp))
      have hPi' := hPi.mono hRankPos hRank
      exact hPi'.toDifferencePi hαpos
  · rcases fin4_eq_cases (tag ξ) with htag | htag | htag | htag
    · exact False.elim (hzero htag)
    · rw [eq_lower_of_tag_one htag] at hξ
      have hsucc := lower_base_is_successor ξ htag
      rcases (cumulative_lower X σ hsucc A).mp hξ with hPi | hSigma
      · have hPi' : BorelHierarchy.IsPi X (BorelHierarchy.successorRank α) A := by
          simpa [BorelHierarchy.successorRank] using hPi
        exact hPi'.toDifferencePi hαpos
      · have hSigma' : BorelHierarchy.IsSigma X (BorelHierarchy.successorRank α) A := by
          simpa [BorelHierarchy.successorRank] using hSigma
        exact hSigma'.toDifferencePi hαpos
    · by_cases hsucc : HasSuccessorBase ξ
      · have hBaseSucc : ∃ β : Ordinal.{0}, (base ξ).val = β + 1 := by
          simpa [HasSuccessorBase] using hsucc
        have hDiff : BorelHierarchy.IsDifferencePi X
            (BorelHierarchy.successorRank α) A := by
          simpa [Cumulative, htag, HasSuccessorBase, hBaseSucc, σ, α,
            BorelHierarchy.successorRank] using hξ
        exact hDiff
      · have hNoBaseSucc : ¬∃ β : Ordinal.{0}, (base ξ).val = β + 1 := by
          simpa [HasSuccessorBase] using hsucc
        have hSigma' : BorelHierarchy.IsSigma X (BorelHierarchy.successorRank α) A := by
          simpa [Cumulative, htag, HasSuccessorBase, hNoBaseSucc, σ, α,
            BorelHierarchy.successorRank] using hξ
        exact hSigma'.toDifferencePi hαpos
    · have hDiff : BorelHierarchy.IsDifferencePi X
          (BorelHierarchy.successorRank α) A := by
        simpa [Cumulative, htag, σ, α, BorelHierarchy.successorRank] using hξ
      exact hDiff

/-- At a nonsuccessor base, a whole-index member is Sigma at the next level. -/
theorem cumulative_whole_to_sigma_at_rank [TopologicalSpace X] (σ : CountableOrdinal)
    (A : Set X) (hNoSucc : ¬∃ β : Ordinal.{0}, σ.val = β + 1)
    (hWhole : Cumulative X (whole σ) A) :
    BorelHierarchy.IsSigma X (BorelHierarchy.successorRank σ.val) A := by
  have hPi := (cumulative_whole_of_not_successor X σ hNoSucc A).mp hWhole
  have hRankPos : 0 < 1 + σ.val :=
    zero_lt_one.trans_le (Order.one_le_iff_ne_zero.mpr (by simp))
  have hSigma := hPi.to_sigma_succ hRankPos
  simpa [BorelHierarchy.successorRank] using hSigma

/-- Whole-index membership is always multiplicative at the successor rank. -/
theorem cumulative_whole_to_pi_at_rank [PseudoMetricSpace X] (σ : CountableOrdinal)
    (A : Set X) (hWhole : Cumulative X (whole σ) A) :
    BorelHierarchy.IsPi X (BorelHierarchy.successorRank σ.val) A := by
  by_cases hsucc : ∃ β : Ordinal.{0}, σ.val = β + 1
  · have hPi := (cumulative_whole_of_successor X σ hsucc A).mp hWhole
    simpa [BorelHierarchy.successorRank] using hPi
  · have hPi := (cumulative_whole_of_not_successor X σ hsucc A).mp hWhole
    have hRankPos : 0 < 1 + σ.val :=
      zero_lt_one.trans_le (Order.one_le_iff_ne_zero.mpr (by simp))
    have hle : 1 + σ.val ≤ BorelHierarchy.successorRank σ.val :=
      le_self_add
    have hPi' := hPi.mono hRankPos hle
    simpa [BorelHierarchy.successorRank] using hPi'

#print axioms eq_whole_of_tag_zero
#print axioms eq_lower_of_tag_one
#print axioms eq_half_of_tag_two
#print axioms cumulative_to_pi_after_successor
#print axioms cumulative_to_difference_pi_at_rank
#print axioms cumulative_whole_to_sigma_at_rank
#print axioms cumulative_whole_to_pi_at_rank

end FractionalOrdinal

end Papers.ComplexityPolishSubgroups20261115
