module

public import Papers.ComplexityPolishSubgroups20261115.TThmAdditiveRanges
public import Papers.ComplexityPolishSubgroups20261115.Helpers.LimitDifferenceDenseBlocks
public import Papers.ComplexityPolishSubgroups20261115.Helpers.JamesSumDualIterated

@[expose] public section

noncomputable section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Topology TopologicalSpace BorelHierarchy BidualImages CanonicalModels
open FractionalOrdinal
open scoped InnerProductSpace Ordinal

attribute [local instance] AdditiveHilbertRangeWitness.instNormedAddCommGroup
  AdditiveHilbertRangeWitness.instNormedSpace AdditiveHilbertRangeWitness.instCompleteSpace
attribute [local instance] CanonicalModels.instDualAdd CanonicalModels.instDualNorm
  CanonicalModels.instDoubleDualAdd CanonicalModels.instDoubleDualNorm

local instance denseHilbertRemarkSeparable : SeparableSpace RealSequenceHilbert :=
  realSequenceHilbert_separable
local instance denseHilbertRemarkPolish : PolishSpace (Multiplicative RealSequenceHilbert) :=
  inferInstanceAs (PolishSpace RealSequenceHilbert)
local instance denseHilbertRemarkMeasurable : MeasurableSpace RealSequenceHilbert :=
  borel RealSequenceHilbert
local instance denseHilbertRemarkBorel : BorelSpace RealSequenceHilbert := ⟨rfl⟩
local instance denseHilbertRemarkTargetMeasurable {η : CountableOrdinal} (W : AdditiveHilbertRangeWitness η) :
    MeasurableSpace W.closedRangeTarget := borel W.closedRangeTarget
local instance denseHilbertRemarkTargetBorel {η : CountableOrdinal} (W : AdditiveHilbertRangeWitness η) :
    BorelSpace W.closedRangeTarget := ⟨rfl⟩

/-- Restriction to the actual closed range closure preserves every row in the
fractional Borel table. -/
theorem dense_additive_operator_cumulative_iff {η : CountableOrdinal}
    (W : AdditiveHilbertRangeWitness η) (ξ : FractionalOrdinal) :
    Cumulative W.closedRangeTarget ξ (range W.denseOperator) ↔
      Cumulative RealSequenceHilbert ξ (range W.operator) := by
  have h := cumulative_image_of_isClosedEmbedding (A := range W.denseOperator)
    (f := (Subtype.val : W.closedRangeTarget → RealSequenceHilbert))
    W.isClosed_closedRangeTarget.isClosedEmbedding_subtypeVal ξ
  exact h.symm.trans (W.denseOperator_range_image ▸ Iff.rfl)

theorem dense_additive_operator_preserves_index {η : CountableOrdinal}
    (W : AdditiveHilbertRangeWitness η) (hBorel : MeasurableSet (range W.operator)) :
    ∃ hDense : MeasurableSet (range W.denseOperator),
      borelIndex W.closedRangeTarget (range W.denseOperator) hDense =
        borelIndex RealSequenceHilbert (range W.operator) hBorel := by
  have hDense := W.denseOperator_range_exact.1.measurable
  have hIndex {B : Set RealSequenceHilbert} (hB : MeasurableSet B)
      (hImage : Subtype.val '' range W.denseOperator = B) :
      borelIndex W.closedRangeTarget (range W.denseOperator) hDense =
        borelIndex RealSequenceHilbert B hB := by
    cases hImage
    exact (borelIndex_image_of_isClosedEmbedding
      (f := (Subtype.val : W.closedRangeTarget → RealSequenceHilbert))
      W.isClosed_closedRangeTarget.isClosedEmbedding_subtypeVal hDense hB).symm
  exact ⟨hDense, hIndex hBorel W.denseOperator_range_image⟩

/-- Remark 12.12 for all parameters of Theorem 12.1. The same operator now has
dense range in its closed Hilbert range closure, and its actual Banach domain
still has separable strong bidual. -/
theorem remark_dense_additive_hilbert (limitBase : CountableOrdinal)
    (hLimit : limitBase.val = 0 ∨ Order.IsSuccLimit limitBase.val) (m : ℕ) :
    let η := additiveRangePredecessor limitBase m
    ∃ W : AdditiveHilbertRangeWitness η,
      (W.closedRangeTarget : Set RealSequenceHilbert) = closure (range W.operator) ∧
      IsClosed (W.closedRangeTarget : Set RealSequenceHilbert) ∧
      CompleteSpace W.closedRangeTarget ∧
      (∀ x y : W.closedRangeTarget,
        ⟪x, y⟫_ℝ = ⟪(x : RealSequenceHilbert), (y : RealSequenceHilbert)⟫_ℝ) ∧
      ¬ FiniteDimensional ℝ W.closedRangeTarget ∧
      (∀ x : W.Domain, (W.denseOperator x : RealSequenceHilbert) = W.operator x) ∧
      DenseRange W.denseOperator ∧ Function.Injective W.denseOperator ∧
      IsCompactOperator W.denseOperator ∧
      SeparableSpace (StrongBidual W.Domain) ∧
      IsSigma W.closedRangeTarget (1 + η.val + 1) (range W.denseOperator) ∧
      ¬ IsPi W.closedRangeTarget (1 + η.val + 1) (range W.denseOperator) ∧
      ∃ hDense : MeasurableSet (range W.denseOperator),
        borelIndex W.closedRangeTarget (range W.denseOperator) hDense =
          match m with
          | 0 => half limitBase
          | k + 1 => nextLower (additiveRangePredecessor limitBase k) := by
  obtain ⟨W, hBorel, hIndex, _, _⟩ := thm_additive_ranges limitBase hLimit m
  obtain ⟨hDense, hIndexPreserved⟩ := dense_additive_operator_preserves_index W hBorel
  exact ⟨W, rfl, W.isClosed_closedRangeTarget, W.isClosed_closedRangeTarget.completeSpace_coe,
    fun x y ↦ W.closedRangeTarget.coe_inner x y, W.closedRangeTarget_not_finiteDimensional,
    fun _ ↦ rfl, W.denseOperator_denseRange, W.denseOperator_injective,
    W.denseOperator_compact, W.separable_bidual, W.denseOperator_range_exact.1,
    W.denseOperator_range_exact.2, hDense, hIndexPreserved.trans hIndex⟩

/-- The seed assertion in Remark 12.12 concerns the literal James sum and its
fourth strong dual. -/
theorem remark_additive_seed_fourth_dual :
    SeparableSpace (StrongDual ℝ (StrongDual ℝ (StrongDual ℝ (StrongDual ℝ jamesDirectSum)))) :=
  JamesSumDual.jamesDirectSum_separable_fourthDual

end Papers.ComplexityPolishSubgroups20261115
