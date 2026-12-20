module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.ExactFractionalIndices

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.FractionalOrdinal

open Set BorelHierarchy
open scoped Ordinal

/-- An exact difference class at a zero or limit base has the upper-half
least index. At this base the preceding half-step is still additive. -/
theorem borelIndex_eq_upper_of_exact_nonsuccessor_difference {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {A : Set X} (hBorel : MeasurableSet A)
    (a : CountableOrdinal) (hNo : ¬ ∃ b : Ordinal.{0}, a.val = b + 1)
    (hD : IsDifferencePi X (successorRank a.val) A)
    (hNonDual : ¬ IsDifferencePi X (successorRank a.val) Aᶜ) :
    borelIndex X A hBorel = upper a := by
  refine borelIndex_eq_of_cumulative_without_earlier hBorel _
    ((cumulative_upper X a A).mpr hD) ?_
  intro η hη hA
  have hHalf : η ≤ half a := by
    rcases lt_iff.mp hη with hBase | ⟨he, ht⟩
    · exact (show η < half a from lt_iff.mpr (Or.inl hBase)).le
    · have hTag : tag η ≤ (2 : Fin 4) := by
        have : tag η < (3 : Fin 4) := ht
        omega
      have hBase : base η = base (half a) := he
      rcases lt_or_eq_of_le hTag with hlt | heq
      · exact (show η < half a from lt_iff.mpr (Or.inr ⟨hBase, hlt⟩)).le
      · exact (eq_of_base_tag_eq hBase heq).le
  have hSigma := (cumulative_half_of_not_successor X a hNo A).mp (cumulative_mono hA hHalf)
  apply hNonDual
  have hPi : IsPi X (successorRank a.val) Aᶜ := by
    simpa only [IsPi, compl_compl, successorRank] using hSigma
  exact hPi.toDifferencePi (successorRank_pos _)

end Papers.ComplexityPolishSubgroups20261115.FractionalOrdinal
