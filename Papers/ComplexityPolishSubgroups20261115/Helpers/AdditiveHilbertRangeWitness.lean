module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.AdditiveRangeHilbertBaseBidual
public import Papers.ComplexityPolishSubgroups20261115.Helpers.AdditiveRangeHilbertBase
public import Papers.ComplexityPolishSubgroups20261115.Helpers.AdditiveRangeSoleckiRank
public import Papers.ComplexityPolishSubgroups20261115.Helpers.JamesAdditiveRange

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Topology TopologicalSpace BorelHierarchy BidualImages CanonicalModels
open scoped Ordinal

attribute [local instance] CanonicalModels.instDualAdd CanonicalModels.instDualNorm
  CanonicalModels.instDoubleDualAdd CanonicalModels.instDoubleDualNorm

/-- The actual Banach domain and compact linear injection for a prescribed
additive operator range in the manuscript's fixed real Hilbert space. -/
structure AdditiveHilbertRangeWitness (η : CountableOrdinal) where
  Domain : Type
  [instNormedAddCommGroup : NormedAddCommGroup Domain]
  [instNormedSpace : NormedSpace ℝ Domain]
  [instCompleteSpace : CompleteSpace Domain]
  separable_bidual : SeparableSpace (StrongBidual Domain)
  operator : Domain →L[ℝ] RealSequenceHilbert
  injective : Function.Injective operator
  compact : IsCompactOperator operator
  range_sigma : IsSigma RealSequenceHilbert (1 + η.val + 1) (range operator)
  range_not_pi : ¬ IsPi RealSequenceHilbert (1 + η.val + 1) (range operator)

/-- The two actual source constructions give every predecessor index. The
published adjacent-stage assertion is the only additional premise. -/
theorem nonempty_additiveHilbertRangeWitness_of_ostrovskii
    (hO : OstrovskiiAdjacentStageStatement jamesDirectSum) (η : CountableOrdinal) :
    Nonempty (AdditiveHilbertRangeWitness η) := by
  let : SeparableSpace RealSequenceHilbert := realSequenceHilbert_separable
  by_cases hZero : η.val = 0
  · have hClass := additiveRangeHilbertDiagonal_range_exact_sigma_two
    refine ⟨⟨RealSequenceHilbert, realSequenceHilbert_separable_bidual, additiveRangeHilbertDiagonal,
      additiveRangeHilbertDiagonal_injective, additiveRangeHilbertDiagonal_compact, ?_, ?_⟩⟩
    · simpa only [hZero, add_zero, one_add_one_eq_two] using hClass.1
    · simpa only [hZero, add_zero, one_add_one_eq_two] using hClass.2
  · have hη : 1 ≤ η.val := Order.one_le_iff_ne_zero.mpr hZero
    obtain ⟨T, _, ⟨W⟩⟩ := exists_james_additive_extension_of_ostrovskii hO η hη
    let : NormedAddCommGroup W.Carrier := W.instNormedAddCommGroup
    let : NormedSpace ℝ W.Carrier := W.instNormedSpace
    let : CompleteSpace W.Carrier := W.instCompleteSpace
    exact ⟨⟨W.Carrier, W.separable_bidual, W.map, W.map_injective, W.map_compact,
      W.range_additive, W.range_not_multiplicative⟩⟩

end Papers.ComplexityPolishSubgroups20261115
