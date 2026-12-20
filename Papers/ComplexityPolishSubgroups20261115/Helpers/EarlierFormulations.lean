module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.RealBVExample
public import Papers.ComplexityPolishSubgroups20261115.TCorAdditiveCounterexample
public import Papers.ComplexityPolishSubgroups20261115.TCorollaryComplexity
public import Papers.ComplexityPolishSubgroups20261115.TTheoremPolishableComplexity

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Topology TopologicalSpace BorelHierarchy CosetComplexity BidualImages
open scoped Ordinal

attribute [local instance] AdditiveHilbertRangeWitness.instNormedAddCommGroup
  AdditiveHilbertRangeWitness.instNormedSpace AdditiveHilbertRangeWitness.instCompleteSpace

local instance earlierFormulationsHilbertSeparable : SeparableSpace RealSequenceHilbert :=
  realSequenceHilbert_separable
local instance earlierFormulationsHilbertPolish : PolishSpace (Multiplicative RealSequenceHilbert) :=
  inferInstanceAs (PolishSpace RealSequenceHilbert)

/-- The rank-two example satisfies the old relative difference-class hypothesis
in an abelian ambient group. The range is exact additive, and its complement
is in the difference class, ruling out the old exact difference conclusion. -/
theorem earlier_formulations_successor_counterexample :
    ∃ W : AdditiveHilbertRangeWitness CountableOrdinal.one,
      soleckiRank W.polishRange = 2 ∧
        sourceInStageDifferencePi W.polishRange CountableOrdinal.one 2 ∧
        IsSigma RealSequenceHilbert 3 (range W.operator) ∧
        ¬ IsPi RealSequenceHilbert 3 (range W.operator) ∧
        IsDifferencePi RealSequenceHilbert 3 (range W.operator)ᶜ := by
  obtain ⟨W, hSigma, hNotPi, hRank, hRelative, _⟩ := cor_additive_counterexample
  have hComplement : IsPi RealSequenceHilbert 3 (range W.operator)ᶜ := by
    simpa only [IsPi, compl_compl] using hSigma
  refine ⟨W, hRank, ?_, hSigma, hNotPi, hComplement.toDifferencePi (by norm_num)⟩
  exact @IsSigma.toDifferencePi _ (soleckiStage W.polishRange CountableOrdinal.one).topology
    2 _ (by norm_num) hRelative

/-- The literal abelian real bounded-variation example witnesses the failure of
the printed potential additive criterion with a difference-class right-hand side. -/
theorem earlier_formulations_potential_counterexample :
    IsDifferencePi (ℕ → Multiplicative ℝ) 2 (RealBVExample.bv0Polish.subgroup : Set _) ∧
      ¬ PotentialComplexity.Sigma 2 (relation RealBVExample.bv0Polish.subgroup) :=
  RealBVExample.example_bv

end Papers.ComplexityPolishSubgroups20261115
