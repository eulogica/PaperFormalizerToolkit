module

public import Papers.ComplexityPolishSubgroups20261115.TAddLemSeed
public import Papers.ComplexityPolishSubgroups20261115.Helpers.AdditiveRangeFiniteTailAssembly

@[expose] public section

noncomputable section

namespace Papers.ComplexityPolishSubgroups20261115

open Set BorelHierarchy TopologicalSpace BidualImages FractionalOrdinal
open scoped Ordinal

local instance : SeparableSpace RealSequenceHilbert := realSequenceHilbert_separable
local instance : PolishSpace (Multiplicative RealSequenceHilbert) :=
  inferInstanceAs (PolishSpace RealSequenceHilbert)
local instance : MeasurableSpace RealSequenceHilbert := borel RealSequenceHilbert
local instance : BorelSpace RealSequenceHilbert := ⟨rfl⟩

/-- Theorem 12.1 with the positive finite index written as `m + 1`. -/
-- @node: thm:thm-additive-ranges
theorem thm_additive_ranges (limitBase : CountableOrdinal)
    (hLimit : limitBase.val = 0 ∨ Order.IsSuccLimit limitBase.val) (m : ℕ) :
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
  let : SeparableSpace jamesDirectSum := jamesDirectSum_separable
  exact additive_ranges_of_ostrovskii (OstrovskiiDerivedOrder (E := jamesDirectSum))
    limitBase hLimit m

end Papers.ComplexityPolishSubgroups20261115
