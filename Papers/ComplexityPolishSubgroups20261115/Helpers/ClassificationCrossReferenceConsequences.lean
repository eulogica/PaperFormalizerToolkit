module

public import Papers.ComplexityPolishSubgroups20261115.TThmAdditiveRanges
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiTwoStageClassification

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set TopologicalSpace BorelHierarchy FractionalOrdinal CosetComplexity BidualImages
open scoped Ordinal

local instance caseTwoDSeparable : SeparableSpace RealSequenceHilbert := realSequenceHilbert_separable
local instance caseTwoDPolish : PolishSpace (Multiplicative RealSequenceHilbert) :=
  inferInstanceAs (PolishSpace RealSequenceHilbert)
noncomputable local instance caseTwoDMeasurable : MeasurableSpace RealSequenceHilbert :=
  borel RealSequenceHilbert
local instance caseTwoDBorel : BorelSpace RealSequenceHilbert := ⟨rfl⟩

/-- The compact Hilbert operator ranges realize the additive alternative of case (2d).
Writing the positive tail as `k + 2` puts the last and earlier tests at `λ + k + 1`
and `λ + k`. Both tests concern the very same operator range with its intrinsic topology. -/
theorem additive_ranges_realize_case_two_d (limitBase : CountableOrdinal)
    (hLimit : limitBase.val = 0 ∨ Order.IsSuccLimit limitBase.val) (k : ℕ) :
    ∃ W : AdditiveHilbertRangeWitness (additiveRangePredecessor limitBase (k + 1)),
      ¬ IsOpen (W.polishRange.subgroup : Set (Multiplicative RealSequenceHilbert)) ∧
      soleckiRank W.polishRange = limitBase.val + ((k + 2 : ℕ) : Ordinal) ∧
      sourceInStageSigma W.polishRange (additiveRangePredecessor limitBase (k + 1)) 2 ∧
      sourceInStageSigma W.polishRange (additiveRangePredecessor limitBase k) 3 ∧
      cosetBorelIndex W.polishRange = nextLower (additiveRangePredecessor limitBase k) := by
  obtain ⟨W, _, hIndex, hRank, hLast⟩ := thm_additive_ranges limitBase hLimit (k + 1)
  have hNonopen : ¬ IsOpen (W.polishRange.subgroup : Set (Multiplicative RealSequenceHilbert)) := by
    intro hOpen
    have hClosed : IsClosed (range W.operator) := W.polishRange.subgroup.isClosed_of_isOpen hOpen
    apply W.range_not_pi
    have hRankPos : (1 : Ordinal) ≤ 1 + (additiveRangePredecessor limitBase (k + 1)).val :=
      le_self_add
    exact ((isPi_one_iff _).2 hClosed).mono zero_lt_one (hRankPos.trans le_self_add)
  have hA : IsSigma (Multiplicative RealSequenceHilbert)
      (1 + (additiveRangePredecessor limitBase k).val + 2) (W.polishRange.subgroup : Set _) := by
    have hDegree : 1 + (additiveRangePredecessor limitBase (k + 1)).val + 1 =
        1 + (additiveRangePredecessor limitBase k).val + 2 := by
      rw [← additiveRangePredecessor_succ limitBase k, CountableOrdinal.succ_val]
      simp only [add_assoc, one_add_one_eq_two]
    exact hDegree ▸ W.range_sigma
  have hEarlier := (stage_terminal_sigma_three_iff_ambient W.polishRange
    (additiveRangePredecessor limitBase k)).2 hA
  exact ⟨W, hNonopen, hRank, hLast, hEarlier, hIndex⟩

end Papers.ComplexityPolishSubgroups20261115
