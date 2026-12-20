module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachCompactRealizationWitness
public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachIndexCases
public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachWeightedVariationExact
public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachSuccessorProduct
public import Papers.ComplexityPolishSubgroups20261115.TThmAdditiveRanges
public import Papers.ComplexityPolishSubgroups20261115.TThmLimitDifference

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.BanachRealizations

open Set Topology TopologicalSpace Order
open BorelHierarchy FractionalOrdinal BidualImages CompactTargetTransfer CanonicalModels SequenceGroups
open scoped ENNReal Ordinal

noncomputable section

local instance banachRealizationTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance banachRealizationHilbertSep : SeparableSpace RealSequenceHilbert :=
  realSequenceHilbert_separable
local instance banachRealizationHilbertMeasurable : MeasurableSpace RealSequenceHilbert :=
  borel RealSequenceHilbert
local instance banachRealizationHilbertBorel : BorelSpace RealSequenceHilbert := ⟨rfl⟩

attribute [local instance] AdditiveHilbertRangeWitness.instNormedAddCommGroup
  AdditiveHilbertRangeWitness.instNormedSpace AdditiveHilbertRangeWitness.instCompleteSpace
  LimitDifferenceHilbertRangeWitness.normedAddCommGroup
  LimitDifferenceHilbertRangeWitness.normedSpace LimitDifferenceHilbertRangeWitness.completeSpace
  LimitDifferenceHilbertRangeWitness.separableSpace

/-- The closed case is a proper line in the real sequence Hilbert space. -/
theorem nonempty_compactRealization_closed :
    Nonempty (CompactRealization (whole CountableOrdinal.zero)) := by
  let y : RealSequenceHilbert := lp.single 2 0 (1 : ℝ)
  have hy : y ≠ 0 := by
    intro he
    have h := congrArg (fun x : RealSequenceHilbert ↦ x 0) he
    simp [y] at h
  let T := ContinuousLinearMap.toSpanSingleton ℝ y
  obtain ⟨hC, hI, hB, hIndex⟩ := closedIndex_of_toSpanSingleton y hy
  have hProper : range T ≠ univ := by
    intro h
    have hx : (lp.single 2 1 (1 : ℝ) : RealSequenceHilbert) ∈ range T := h ▸ mem_univ _
    obtain ⟨r, hr⟩ := hx
    have he := congrArg (fun x : RealSequenceHilbert ↦ x 1) hr
    change (r • y) 1 = _ at he
    simp [y, lp.coeFn_smul] at he
  exact ⟨⟨RealSequenceHilbert, ⟨ℝ, T, hI, hC⟩, hProper, ⟨hB, hIndex⟩⟩⟩

/-- The actual diagonal and the later additive examples of Theorem 12.1. -/
theorem nonempty_compactRealization_additive (limitBase : CountableOrdinal)
    (hLimit : limitBase.val = 0 ∨ IsSuccLimit limitBase.val) (m : ℕ) :
    Nonempty (CompactRealization (match m with
      | 0 => half limitBase
      | k + 1 => nextLower (additiveRangePredecessor limitBase k))) := by
  obtain ⟨W, hB, hIndex, _, _⟩ := thm_additive_ranges limitBase hLimit m
  let : SeparableSpace (StrongBidual W.Domain) := W.separable_bidual
  let : SeparableSpace W.Domain := separableSpace_of_separable_bidual W.Domain
  have hProper : range W.operator ≠ univ := by
    intro h
    apply W.range_not_pi
    rw [h]
    simpa only [IsPi, compl_univ, successorRank] using
      (IsSigma.empty_of_pos (X := RealSequenceHilbert)
        (successorRank_pos (additiveRangePredecessor limitBase m).val))
  exact ⟨⟨RealSequenceHilbert, ⟨W.Domain, W.operator, W.injective, W.compact⟩, hProper,
    ⟨hB, hIndex⟩⟩⟩

/-- The base difference example and the limit difference examples of Theorem 13.1. -/
theorem nonempty_compactRealization_upper (limitBase : CountableOrdinal)
    (hLimit : limitBase.val = 0 ∨ IsSuccLimit limitBase.val) :
    Nonempty (CompactRealization (upper limitBase)) := by
  rcases hLimit with hz | hLim
  · have he : limitBase = CountableOrdinal.zero := Subtype.ext hz
    subst limitBase
    obtain ⟨hB, hIndex⟩ := weightedVariationOperator_range_index
    have hProper : range weightedVariationOperator ≠ univ := fun e ↦
      constantWeightedVariationRow_not_mem_range (e ▸ mem_univ _)
    let : SeparableSpace VariationDomain :=
      inferInstanceAs (SeparableSpace (L1Rows (Multiplicative ℝ)))
    exact ⟨⟨RealSequenceHilbert, ⟨VariationDomain, weightedVariationOperator,
      weightedVariationOperator_injective, weightedVariationOperator_compact⟩, hProper,
      ⟨hB, hIndex⟩⟩⟩
  · obtain ⟨W, hB, _, _, _, hIndex, _, hNoDual⟩ := thm_limit_difference limitBase hLim
    have hProper : range W.operator ≠ univ := by
      intro h
      apply hNoDual
      rw [h, compl_univ]
      exact (IsSigma.empty_of_pos (X := RealSequenceHilbert) (by positivity)).toDifferencePi
        (by positivity)
    exact ⟨⟨RealSequenceHilbert, ⟨W.Domain, W.operator, W.injective, W.compact⟩, hProper,
      ⟨hB, hIndex⟩⟩⟩

end

end Papers.ComplexityPolishSubgroups20261115.BanachRealizations
