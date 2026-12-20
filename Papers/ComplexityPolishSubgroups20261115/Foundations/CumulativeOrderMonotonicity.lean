module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.CumulativeMonotonicity

/-!
# Cross-base monotonicity for the cumulative fractional Borel classes

This candidate handles indices whose ordinal bases are strictly ordered. The remaining
same-base tag transitions are treated separately, so the proof does not infer them from a
coarse rank estimate.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.FractionalOrdinal

open Set
open scoped Ordinal

universe u

variable {X : Type u}

/-- At a nonsuccessor target base, a previous successor rank fits below its ordinary level. -/
theorem successorRank_step_to_regular {α β : Ordinal.{0}} (hαβ : α < β)
    (hβ : ¬∃ γ : Ordinal.{0}, β = γ + 1) :
    BorelHierarchy.successorRank α + 1 ≤ 1 + β := by
  have hα1le : α + 1 ≤ β := Order.add_one_le_of_lt hαβ
  have hα1lt : α + 1 < β :=
    lt_of_le_of_ne hα1le (fun heq ↦ hβ ⟨α, heq.symm⟩)
  have hα2le : α + 1 + 1 ≤ β := Order.add_one_le_of_lt hα1lt
  have h := add_le_add_right hα2le 1
  simpa [BorelHierarchy.successorRank, add_assoc] using h

/-- Strictly larger ordinal bases imply inclusion in the cumulative class at the later index. -/
theorem cumulative_mono_of_base_lt [PseudoMetricSpace X] {ξ η : FractionalOrdinal}
    {A : Set X} (hξ : Cumulative X ξ A) (hbase : base ξ < base η) :
    Cumulative X η A := by
  classical
  let σ := base ξ
  let τ := base η
  let α := σ.val
  let β := τ.val
  have hbaseVal : α < β := hbase
  have hSourcePi : BorelHierarchy.IsPi X (BorelHierarchy.successorRank α + 1) A :=
    cumulative_to_pi_after_successor ξ A hξ
  have hSourceLevelPos : 0 < BorelHierarchy.successorRank α + 1 :=
    lt_trans (successorRank_pos α) (lt_add_one (BorelHierarchy.successorRank α))
  have hStep : BorelHierarchy.successorRank α + 1 ≤ BorelHierarchy.successorRank β :=
    BorelHierarchy.successorRank_step hbaseVal
  rcases fin4_eq_cases (tag η) with htag | htag | htag | htag
  · by_cases hsucc : HasSuccessorBase η
    · have hBaseSucc : ∃ γ : Ordinal.{0}, τ.val = γ + 1 := by
        simpa [HasSuccessorBase] using hsucc
      have hPi := hSourcePi.mono hSourceLevelPos hStep
      simpa [Cumulative, htag, HasSuccessorBase, hBaseSucc, τ, β,
        BorelHierarchy.successorRank] using hPi
    · have hNoBaseSucc : ¬∃ γ : Ordinal.{0}, τ.val = γ + 1 := by
        simpa [HasSuccessorBase] using hsucc
      have hPiLevel : BorelHierarchy.IsPi X (1 + β) A := by
        have hRank := successorRank_step_to_regular hbaseVal hNoBaseSucc
        exact hSourcePi.mono hSourceLevelPos hRank
      simpa [Cumulative, htag, HasSuccessorBase, hNoBaseSucc, τ, β,
        BorelHierarchy.successorRank] using hPiLevel
  · have hsucc := lower_base_is_successor η htag
    have hPi := hSourcePi.mono hSourceLevelPos hStep
    have hLower : BorelHierarchy.IsPi X (BorelHierarchy.successorRank β) A ∨
        BorelHierarchy.IsSigma X (BorelHierarchy.successorRank β) A := Or.inl hPi
    simpa [Cumulative, htag, τ, β, BorelHierarchy.successorRank] using hLower
  · by_cases hsucc : HasSuccessorBase η
    · have hBaseSucc : ∃ γ : Ordinal.{0}, τ.val = γ + 1 := by
        simpa [HasSuccessorBase] using hsucc
      have hPi := hSourcePi.mono hSourceLevelPos hStep
      have hDiff := hPi.toDifferencePi (successorRank_pos β)
      simpa [Cumulative, htag, HasSuccessorBase, hBaseSucc, τ, β,
        BorelHierarchy.successorRank] using hDiff
    · have hNoBaseSucc : ¬∃ γ : Ordinal.{0}, τ.val = γ + 1 := by
        simpa [HasSuccessorBase] using hsucc
      have hSigma : BorelHierarchy.IsSigma X
          (BorelHierarchy.successorRank α + 1 + 1) A :=
        hSourcePi.to_sigma_succ hSourceLevelPos
      have hSigmaLevelPos : 0 < BorelHierarchy.successorRank α + 1 + 1 :=
        lt_trans hSourceLevelPos (lt_add_one (BorelHierarchy.successorRank α + 1))
      have hRank := BorelHierarchy.successorRank_step_two hbaseVal hNoBaseSucc
      have hRank' : BorelHierarchy.successorRank α + 1 + 1 ≤
          BorelHierarchy.successorRank β := by
        calc
          BorelHierarchy.successorRank α + 1 + 1 =
              BorelHierarchy.successorRank α + (1 + 1) := by rw [add_assoc]
          _ = BorelHierarchy.successorRank α + 2 := by norm_num
          _ ≤ BorelHierarchy.successorRank β := hRank
      have hSigmaTarget := hSigma.mono hSigmaLevelPos hRank'
      simpa [Cumulative, htag, HasSuccessorBase, hNoBaseSucc, τ, β,
        BorelHierarchy.successorRank] using hSigmaTarget
  · have hPi := hSourcePi.mono hSourceLevelPos hStep
    have hDiff := hPi.toDifferencePi (successorRank_pos β)
    simpa [Cumulative, htag, τ, β, BorelHierarchy.successorRank] using hDiff

/-- Fractional indices with the same base and tag are equal. -/
theorem eq_of_base_tag_eq {ξ η : FractionalOrdinal} (hbase : base ξ = base η)
    (htag : tag ξ = tag η) : ξ = η := by
  apply Subtype.ext
  apply Prod.ext
  · exact hbase
  · exact htag

/-- At a fixed base, cumulative membership is monotone in the four-tag order. -/
theorem cumulative_mono_of_base_eq [PseudoMetricSpace X] {ξ η : FractionalOrdinal}
    {A : Set X} (hξ : Cumulative X ξ A) (hbase : base ξ = base η)
    (htag : tag ξ ≤ tag η) : Cumulative X η A := by
  classical
  rcases fin4_eq_cases (tag η) with hη0 | hη1 | hη2 | hη3
  · rcases fin4_eq_cases (tag ξ) with hξ0 | hξ1 | hξ2 | hξ3
    · have hEq : ξ = η := eq_of_base_tag_eq hbase (hξ0.trans hη0.symm)
      simpa [hEq] using hξ
    · have hbad : (1 : Fin 4) ≤ 0 := by
        rw [hξ1, hη0] at htag
        exact htag
      exact False.elim ((by decide : ¬ ((1 : Fin 4) ≤ 0)) hbad)
    · have hbad : (2 : Fin 4) ≤ 0 := by
        rw [hξ2, hη0] at htag
        exact htag
      exact False.elim ((by decide : ¬ ((2 : Fin 4) ≤ 0)) hbad)
    · have hbad : (3 : Fin 4) ≤ 0 := by
        rw [hξ3, hη0] at htag
        exact htag
      exact False.elim ((by decide : ¬ ((3 : Fin 4) ≤ 0)) hbad)
  · rcases fin4_eq_cases (tag ξ) with hξ0 | hξ1 | hξ2 | hξ3
    · have hWholeEq : ξ = whole (base η) := by
        calc
          ξ = whole (base ξ) := eq_whole_of_tag_zero hξ0
          _ = whole (base η) := congrArg whole hbase
      have hWhole : Cumulative X (whole (base η)) A := by
        simpa [hWholeEq] using hξ
      have hPi := cumulative_whole_to_pi_at_rank (base η) A hWhole
      have hSucc : ∃ β : Ordinal.{0}, (base η).val = β + 1 :=
        lower_base_is_successor η hη1
      have hLower : Cumulative X (lower (base η) hSucc) A :=
        (cumulative_lower X (base η) hSucc A).2 (Or.inl hPi)
      rw [eq_lower_of_tag_one hη1]
      exact hLower
    · have hEq : ξ = η := eq_of_base_tag_eq hbase (hξ1.trans hη1.symm)
      simpa [hEq] using hξ
    · have hbad : (2 : Fin 4) ≤ 1 := by
        rw [hξ2, hη1] at htag
        exact htag
      exact False.elim ((by decide : ¬ ((2 : Fin 4) ≤ 1)) hbad)
    · have hbad : (3 : Fin 4) ≤ 1 := by
        rw [hξ3, hη1] at htag
        exact htag
      exact False.elim ((by decide : ¬ ((3 : Fin 4) ≤ 1)) hbad)
  · rcases fin4_eq_cases (tag ξ) with hξ0 | hξ1 | hξ2 | hξ3
    · have hWholeEq : ξ = whole (base η) := by
        calc
          ξ = whole (base ξ) := eq_whole_of_tag_zero hξ0
          _ = whole (base η) := congrArg whole hbase
      have hWhole : Cumulative X (whole (base η)) A := by
        simpa [hWholeEq] using hξ
      by_cases hsucc : HasSuccessorBase η
      · have hDiff : BorelHierarchy.IsDifferencePi X
            (BorelHierarchy.successorRank (base η).val) A := by
          simpa [hbase] using cumulative_to_difference_pi_at_rank ξ A hξ
        have hBaseSucc : ∃ β : Ordinal.{0}, (base η).val = β + 1 := by
          simpa [HasSuccessorBase] using hsucc
        have hHalf : Cumulative X (half (base η)) A := by
          simpa [Cumulative, HasSuccessorBase, hBaseSucc, BorelHierarchy.successorRank]
            using hDiff
        rw [eq_half_of_tag_two hη2]
        exact hHalf
      · have hNoBaseSucc : ¬∃ β : Ordinal.{0}, (base η).val = β + 1 := by
          simpa [HasSuccessorBase] using hsucc
        have hSigma := cumulative_whole_to_sigma_at_rank (base η) A hNoBaseSucc hWhole
        have hHalf : Cumulative X (half (base η)) A :=
          (cumulative_half_of_not_successor X (base η) hNoBaseSucc A).2 hSigma
        rw [eq_half_of_tag_two hη2]
        exact hHalf
    · have hDiff : BorelHierarchy.IsDifferencePi X
          (BorelHierarchy.successorRank (base η).val) A := by
        simpa [hbase] using cumulative_to_difference_pi_at_rank ξ A hξ
      have hBaseSucc : ∃ β : Ordinal.{0}, (base η).val = β + 1 := by
        simpa [hbase] using lower_base_is_successor ξ hξ1
      have hHalf : Cumulative X (half (base η)) A := by
        simpa [Cumulative, HasSuccessorBase, hBaseSucc, BorelHierarchy.successorRank]
          using hDiff
      rw [eq_half_of_tag_two hη2]
      exact hHalf
    · have hEq : ξ = η := eq_of_base_tag_eq hbase (hξ2.trans hη2.symm)
      simpa [hEq] using hξ
    · have hbad : (3 : Fin 4) ≤ 2 := by
        rw [hξ3, hη2] at htag
        exact htag
      exact False.elim ((by decide : ¬ ((3 : Fin 4) ≤ 2)) hbad)
  · have hDiff : BorelHierarchy.IsDifferencePi X
        (BorelHierarchy.successorRank (base η).val) A := by
      simpa [hbase] using cumulative_to_difference_pi_at_rank ξ A hξ
    have hUpper : Cumulative X (upper (base η)) A :=
      (cumulative_upper X (base η) A).2 hDiff
    rw [eq_upper_of_tag_three hη3]
    exact hUpper

/-- Cumulative membership is monotone for arbitrary ordered fractional indices. -/
theorem cumulative_mono [PseudoMetricSpace X] {ξ η : FractionalOrdinal} {A : Set X}
    (hξ : Cumulative X ξ A) (hξη : ξ ≤ η) : Cumulative X η A := by
  rcases lt_or_eq_of_le hξη with hlt | heq
  · rcases lt_iff.mp hlt with hbase | ⟨hbase, htag⟩
    · exact cumulative_mono_of_base_lt hξ hbase
    · exact cumulative_mono_of_base_eq hξ hbase (le_of_lt htag)
  · rw [← heq]
    exact hξ

#print axioms successorRank_step_to_regular
#print axioms cumulative_mono_of_base_lt
#print axioms cumulative_mono_of_base_eq
#print axioms cumulative_mono

end Papers.ComplexityPolishSubgroups20261115.FractionalOrdinal
