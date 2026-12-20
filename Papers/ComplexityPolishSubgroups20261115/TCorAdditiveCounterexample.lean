module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.LimitDifferenceCofinalBlocks

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Topology TopologicalSpace BorelHierarchy BidualImages
open scoped Ordinal

attribute [local instance] AdditiveHilbertRangeWitness.instNormedAddCommGroup
  AdditiveHilbertRangeWitness.instNormedSpace AdditiveHilbertRangeWitness.instCompleteSpace

local instance counterexampleHilbertSep : SeparableSpace RealSequenceHilbert :=
  realSequenceHilbert_separable
local instance counterexampleAmbientPolish : PolishSpace (Multiplicative RealSequenceHilbert) :=
  inferInstanceAs (PolishSpace RealSequenceHilbert)

/-- The exact `Σ₃` Banach operator range at the first nonzero successor
predecessor, with the obstruction to the proposed level-two intersection. -/
-- @node: thm:cor-additive-counterexample
theorem cor_additive_counterexample :
    ∃ W : AdditiveHilbertRangeWitness CountableOrdinal.one,
      IsSigma RealSequenceHilbert 3 (range W.operator) ∧
        ¬ IsPi RealSequenceHilbert 3 (range W.operator) ∧
        soleckiRank W.polishRange = 2 ∧ sourceInStageSigma W.polishRange CountableOrdinal.one 2 ∧
        ¬ ∃ B C : Set RealSequenceHilbert, IsSigma RealSequenceHilbert 2 B ∧
          IsPi RealSequenceHilbert 2 C ∧ range W.operator = B ∩ C := by
  obtain ⟨W, _⟩ := exists_norm_le_one_additiveHilbertRangeWitness CountableOrdinal.one
  have hThree : 1 + CountableOrdinal.one.val + 1 = 3 := by
    change (1 : Ordinal.{0}) + 1 + 1 = 3
    norm_num
  have hSigma : IsSigma RealSequenceHilbert 3 (range W.operator) := hThree ▸ W.range_sigma
  have hNotPi : ¬ IsPi RealSequenceHilbert 3 (range W.operator) := hThree ▸ W.range_not_pi
  have ⟨hRank, hStage⟩ := soleckiRank_and_relative_sigmaTwo_of_exact_additive W.polishRange
    CountableOrdinal.one W.range_sigma W.range_not_pi
  refine ⟨W, hSigma, hNotPi, ?_, hStage, ?_⟩
  · simpa only [CountableOrdinal.one, one_add_one_eq_two] using hRank
  · rintro ⟨B, C, hB, hC, hEq⟩
    have hTwo : (0 : Ordinal.{0}) < 2 := by norm_num
    have hPiB : IsPi RealSequenceHilbert 3 B := by
      simpa only [show (2 : Ordinal.{0}) + 1 = 3 by norm_num] using hB.to_pi_succ hTwo
    have hTwoLe : (2 : Ordinal.{0}) ≤ 3 := by
      simpa only [show (2 : Ordinal.{0}) + 1 = 3 by norm_num] using (lt_add_one (2 : Ordinal.{0})).le
    have hPiC : IsPi RealSequenceHilbert 3 C := hC.mono hTwo hTwoLe
    exact hNotPi (hEq ▸ hPiB.inter_of_pos (by norm_num) hPiC)

end Papers.ComplexityPolishSubgroups20261115
