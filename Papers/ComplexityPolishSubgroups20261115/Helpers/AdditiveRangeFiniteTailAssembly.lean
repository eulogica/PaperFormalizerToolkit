module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.AdditiveHilbertRangeClassification
public import Papers.ComplexityPolishSubgroups20261115.Helpers.AdditiveRangeFiniteTail

@[expose] public section

noncomputable section

namespace Papers.ComplexityPolishSubgroups20261115

open Set BorelHierarchy TopologicalSpace BidualImages FractionalOrdinal
open scoped Ordinal

local instance : SeparableSpace RealSequenceHilbert := realSequenceHilbert_separable
local instance : PolishSpace (Multiplicative RealSequenceHilbert) := inferInstanceAs (PolishSpace RealSequenceHilbert)
local instance : MeasurableSpace RealSequenceHilbert := borel RealSequenceHilbert
local instance : BorelSpace RealSequenceHilbert := ⟨rfl⟩

/-- The two fractional indices in Theorem 12.1 on the literal range, with
the positive finite tail written as `m + 1`. -/
theorem additiveHilbertRangeWitness_borelIndex_finite_tail (limitBase : CountableOrdinal)
    (hLimit : limitBase.val = 0 ∨ Order.IsSuccLimit limitBase.val) (m : ℕ)
    (W : AdditiveHilbertRangeWitness (additiveRangePredecessor limitBase m))
    (hBorel : MeasurableSet (range W.operator)) :
    borelIndex RealSequenceHilbert (range W.operator) hBorel =
      match m with
      | 0 => half limitBase
      | k + 1 => nextLower (additiveRangePredecessor limitBase k) := by
  cases m with
  | zero =>
      have hNo : ¬ ∃ b : Ordinal, (additiveRangePredecessor limitBase 0).val = b + 1 := by
        simpa only [additiveRangePredecessor_zero] using not_successor_of_zero_or_limit limitBase hLimit
      simpa only [additiveRangePredecessor_zero] using (W.borelIndex_cases hBorel).2 hNo
  | succ k =>
      have hSucc : ∃ b : Ordinal, (additiveRangePredecessor limitBase (k + 1)).val = b + 1 :=
        ⟨(additiveRangePredecessor limitBase k).val, (additiveRangePredecessor_add_one limitBase k).symm⟩
      rw [(W.borelIndex_cases hBorel).1 hSucc]
      exact eq_of_base_tag_eq (additiveRangePredecessor_succ limitBase k).symm rfl

/-- The exact additive range realization with its Polish subgroup, fractional
index and rank. The published adjacent-stage assertion is explicit. -/
theorem additive_ranges_of_ostrovskii (hO : OstrovskiiAdjacentStageStatement jamesDirectSum)
    (limitBase : CountableOrdinal) (hLimit : limitBase.val = 0 ∨ Order.IsSuccLimit limitBase.val) (m : ℕ) :
    let η := additiveRangePredecessor limitBase m
    ∃ W : AdditiveHilbertRangeWitness η,
      ∃ hBorel : MeasurableSet (range W.operator),
        (borelIndex RealSequenceHilbert (range W.operator) hBorel =
          match m with
          | 0 => half limitBase
          | k + 1 => nextLower (additiveRangePredecessor limitBase k)) ∧
        soleckiRank W.polishRange = limitBase.val + ((m + 1 : ℕ) : Ordinal) ∧
        let S := soleckiStage W.polishRange η
        @IsSigma S.subgroup S.topology 2
          {x : S.subgroup | (x : Multiplicative RealSequenceHilbert) ∈ W.polishRange.subgroup} := by
  obtain ⟨W⟩ := nonempty_additiveHilbertRangeWitness_of_ostrovskii hO (additiveRangePredecessor limitBase m)
  have hBorel : MeasurableSet (range W.operator) := W.polishRange.borel_carrier
  have hRank := W.solecki_rank_and_relative_class
  refine ⟨W, hBorel, ?_, hRank.1.trans (additiveRangePredecessor_add_one limitBase m), hRank.2⟩
  have hIndex := additiveHilbertRangeWitness_borelIndex_finite_tail limitBase hLimit m W hBorel
  cases m <;> exact hIndex

end Papers.ComplexityPolishSubgroups20261115
