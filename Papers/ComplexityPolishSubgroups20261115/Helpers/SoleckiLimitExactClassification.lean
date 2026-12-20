module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiRelativeStabilization
public import Papers.ComplexityPolishSubgroups20261115.Helpers.ExactFractionalIndices
public import Papers.ComplexityPolishSubgroups20261115.TTheoremCharacterizeSolecki
public import Papers.ComplexityPolishSubgroups20261115.TLemmaLimitComplexity
public import Papers.ComplexityPolishSubgroups20261115.TTheoremPolishableComplexity

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Order Topology TopologicalSpace BorelHierarchy FractionalOrdinal CosetComplexity
open scoped Ordinal

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]

theorem soleckiStage_at_exact_rank (H : PolishSubgroup G) (a : CountableOrdinal)
    (ha : soleckiRank H = a.val) : soleckiStage H a = H := by
  obtain ⟨b, hb, hStage⟩ := exists_soleckiRank_stage_eq H
  have hba : b = a := Subtype.ext (hb.trans ha)
  rwa [hba] at hStage

private theorem not_successor_of_zero_or_isSuccLimit (a : CountableOrdinal)
    (ha : a.val = 0 ∨ IsSuccLimit a.val) : ¬ ∃ b : Ordinal.{0}, a.val = b + 1 := by
  rintro ⟨b, hb⟩
  rcases ha with hZero | hLim
  · exact (ne_of_gt ((show (0 : Ordinal.{0}) ≤ b from bot_le).trans_lt (lt_add_one b)))
      (hb.symm.trans hZero)
  · have hh := hLim.succ_lt (hb ▸ lt_add_one b)
    exact (lt_irrefl a.val) (by simpa only [succ_eq_add_one, ← hb] using hh)

omit [Group G] [IsTopologicalGroup G] [PolishSpace G] in
private theorem positive_of_isSigma {b : Ordinal.{0}} {A : Set G} (h : IsSigma G b A) : 0 < b := by
  cases h with
  | openSet _ => exact zero_lt_one
  | lowerUnion _ _ hβ _ => exact (hβ 0).1.trans (hβ 0).2

/-- The zero and limit rank cases of the fractional table, with the
actual nonselfdual ambient multiplicative class. -/
theorem soleckiLimit_exact_ambient_pi (H : PolishSubgroup G)
    (hNonopen : ¬ IsOpen (H.subgroup : Set G)) (a : CountableOrdinal)
    (ha : a.val = 0 ∨ IsSuccLimit a.val) (hRank : soleckiRank H = a.val) :
    cosetBorelIndex H = whole a ∧ IsPi G (1 + a.val) (H.subgroup : Set G) ∧
      ¬ IsSigma G (1 + a.val) (H.subgroup : Set G) := by
  let _ : PseudoMetricSpace G := pseudoMetrizableSpacePseudoMetric G
  let _ : MeasurableSpace G := borel G
  let _ : BorelSpace G := ⟨rfl⟩
  have hNo := not_successor_of_zero_or_isSuccLimit a ha
  have hStage := soleckiStage_at_exact_rank H a hRank
  have hCum := (theorem_characterize_solecki H a).1.1.2
  rw [hStage] at hCum
  have hPi := (cumulative_whole_of_not_successor G a hNo _).mp hCum
  have hNot : ¬ IsSigma G (1 + a.val) (H.subgroup : Set G) := by
    intro hSigma
    rcases ha with hZero | hLim
    · apply hNonopen
      exact (isSigma_one_iff G).mp (by simpa only [hZero, add_zero] using hSigma)
    · have hAdd : (1 : Ordinal.{0}) + a.val = a.val :=
        Ordinal.one_add_of_omega0_le (Ordinal.omega0_le_of_isSuccLimit hLim)
      rw [hAdd] at hSigma
      obtain ⟨b, hba, hSmall⟩ := limit_complexity H a hLim hSigma
      have hb : 0 < b.val := positive_of_isSigma hSmall
      have hLe : b.val ≤ 1 + b.val + 1 := calc
        b.val = 0 + b.val := (zero_add _).symm
        _ ≤ 1 + b.val := add_le_add_left zero_le_one _
        _ ≤ 1 + b.val + 1 := le_self_add
      have hSubset := soleckiStage_le_of_isPi H b H.subgroup le_rfl (hSmall.mono hb hLe)
      have hEq := PolishSubgroup.eq_of_subgroup_eq _ _
        (le_antisymm hSubset (soleckiStage_contains H b))
      exact (not_le_of_gt hba) (hRank ▸ soleckiRank_le_of_stage_eq H b hEq)
  have hWhole : wholeRank a = 1 + a.val := if_neg hNo
  refine ⟨borelIndex_eq_whole_of_exact_pi H.borel_carrier a ?_ ?_, hPi, hNot⟩
  · rwa [hWhole]
  · rwa [hWhole]

end Papers.ComplexityPolishSubgroups20261115
