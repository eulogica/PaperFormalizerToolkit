module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachCompactProduct
public import Papers.ComplexityPolishSubgroups20261115.Helpers.LimitDifferenceCofinalBlocks

/-! Instantiation of the successor product by the checked additive family of Theorem 12.1. -/

@[expose] public section

noncomputable section

namespace Papers.ComplexityPolishSubgroups20261115.BanachCompactProduct

open Set TopologicalSpace BorelHierarchy FractionalOrdinal BidualImages CanonicalModels
open scoped Ordinal

attribute [local instance] AdditiveHilbertRangeWitness.instNormedAddCommGroup
  AdditiveHilbertRangeWitness.instNormedSpace AdditiveHilbertRangeWitness.instCompleteSpace

local instance : SeparableSpace RealSequenceHilbert := realSequenceHilbert_separable

variable {F Y : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [SeparableSpace F]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [SeparableSpace Y]

local instance successorProductMeasurable : MeasurableSpace (RealSequenceHilbert × Y) :=
  borel (RealSequenceHilbert × Y)

local instance successorProductBorel : BorelSpace (RealSequenceHilbert × Y) := ⟨rfl⟩

/-- Any given multiplicative compact factor at level `1 + a + 1` pairs with an actual
additive operator of Theorem 12.1. This construction realizes the least index `a + 1/2`
when `a` is a successor. -/
theorem exists_product_with_additive_factor
    (a : CountableOrdinal) (ha : ∃ b : Ordinal.{0}, a.val = b + 1)
    (U : F →L[ℝ] Y) (hU : Function.Injective U) (hcU : IsCompactOperator U)
    (hB : IsPi Y (successorRank a.val) (range U))
    (hNotSigma : ¬ IsSigma Y (successorRank a.val) (range U)) :
    ∃ W : AdditiveHilbertRangeWitness a,
      let P := W.operator.prodMap U
      SeparableSpace W.Domain ∧ Function.Injective P ∧ IsCompactOperator P ∧
        range P ≠ univ ∧ ∃ hBorel : MeasurableSet (range P),
          borelIndex (RealSequenceHilbert × Y) (range P) hBorel = half a := by
  obtain ⟨W, _⟩ := exists_norm_le_one_additiveHilbertRangeWitness a
  let : SeparableSpace (StrongBidual W.Domain) := W.separable_bidual
  let : SeparableSpace W.Domain := separableSpace_of_separable_bidual W.Domain
  exact ⟨W, inferInstance, compact_product_successor_index W.injective hU W.compact hcU
    a ha W.range_sigma W.range_not_pi hB hNotSigma⟩

end Papers.ComplexityPolishSubgroups20261115.BanachCompactProduct
