module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.ExactFractionalIndices

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.FractionalOrdinal

open Set BorelHierarchy
open scoped Ordinal

/-- Exact additive membership at the successor-base lower row is equivalent
to attaining that row as the least fractional index. -/
theorem borelIndex_eq_lower_iff_exact_successor_sigma {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {A : Set X} (hBorel : MeasurableSet A)
    (a : CountableOrdinal) (ha : ∃ b : Ordinal.{0}, a.val = b + 1) :
    borelIndex X A hBorel = lower a ha ↔
      IsSigma X (successorRank a.val) A ∧ ¬ IsPi X (successorRank a.val) A := by
  constructor
  · intro h
    have hLeast := borelIndex_isLeast X A hBorel
    rw [h] at hLeast
    exact sigma_not_pi_of_isLeast_lower X a ha A hLeast
  · rintro ⟨hSigma, hNotPi⟩
    refine borelIndex_eq_of_cumulative_without_earlier hBorel _
      ((cumulative_lower X a ha A).mpr (Or.inr hSigma)) ?_
    intro η hη hCum
    have hle : η ≤ whole a := by
      rcases lt_iff.mp hη with hBase | ⟨hBase, hTag⟩
      · exact (show η < whole a from lt_iff.mpr (Or.inl hBase)).le
      · have hZero : tag η = 0 := by
          have : tag η < (1 : Fin 4) := hTag
          omega
        exact (eq_of_base_tag_eq hBase hZero : η = whole a).le
    exact hNotPi ((cumulative_whole_of_successor X a ha A).mp (cumulative_mono hCum hle))

end Papers.ComplexityPolishSubgroups20261115.FractionalOrdinal
