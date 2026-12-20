module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.AdditiveHilbertRangeWitness

@[expose] public section

noncomputable section

namespace Papers.ComplexityPolishSubgroups20261115.AdditiveHilbertRangeWitness

open Set Topology TopologicalSpace BorelHierarchy BidualImages CanonicalModels FractionalOrdinal
open scoped Ordinal

attribute [local instance] AdditiveHilbertRangeWitness.instNormedAddCommGroup
  AdditiveHilbertRangeWitness.instNormedSpace AdditiveHilbertRangeWitness.instCompleteSpace

local instance : SeparableSpace RealSequenceHilbert := realSequenceHilbert_separable
local instance : PolishSpace (Multiplicative RealSequenceHilbert) := inferInstanceAs (PolishSpace RealSequenceHilbert)
local instance : MeasurableSpace RealSequenceHilbert := borel RealSequenceHilbert
local instance : BorelSpace RealSequenceHilbert := ⟨rfl⟩

variable {η : CountableOrdinal}

/-- The range with the complete topology transported from its Banach domain. -/
noncomputable def polishRange (W : AdditiveHilbertRangeWitness η) :
    PolishSubgroup (Multiplicative RealSequenceHilbert) := by
  let : SeparableSpace (StrongBidual W.Domain) := W.separable_bidual
  let : SeparableSpace W.Domain := separableSpace_of_separable_bidual W.Domain
  let : PolishSpace (Multiplicative W.Domain) := inferInstanceAs (PolishSpace W.Domain)
  exact PolishSubgroup.ofContinuousInjectiveHom W.operator.toLinearMap.toAddMonoidHom.toMultiplicative
    W.operator.continuous W.injective

theorem polishRange_carrier (W : AdditiveHilbertRangeWitness η) :
    (W.polishRange.subgroup : Set (Multiplicative RealSequenceHilbert)) = range W.operator := rfl

theorem solecki_rank_and_relative_class (W : AdditiveHilbertRangeWitness η) :
    soleckiRank W.polishRange = η.val + 1 ∧
      let S := soleckiStage W.polishRange η
      @IsSigma S.subgroup S.topology 2 {x : S.subgroup | (x : Multiplicative RealSequenceHilbert) ∈ W.polishRange.subgroup} :=
  soleckiRank_and_relative_sigmaTwo_of_exact_additive W.polishRange η W.range_sigma W.range_not_pi

theorem borelIndex_cases (W : AdditiveHilbertRangeWitness η)
    (hBorel : MeasurableSet (range W.operator)) :
    (∀ hSucc : ∃ b : Ordinal.{0}, η.val = b + 1,
      borelIndex RealSequenceHilbert (range W.operator) hBorel = lower η hSucc) ∧
    ((¬ ∃ b : Ordinal.{0}, η.val = b + 1) →
      borelIndex RealSequenceHilbert (range W.operator) hBorel = half η) := by
  constructor
  · intro hSucc
    exact (borelIndex_eq_lower_iff_exact_successor_sigma hBorel η hSucc).mpr ⟨W.range_sigma, W.range_not_pi⟩
  · intro hNo
    exact borelIndex_eq_half_of_exact_nonsuccessor_sigma hBorel η hNo W.range_sigma W.range_not_pi

end Papers.ComplexityPolishSubgroups20261115.AdditiveHilbertRangeWitness
