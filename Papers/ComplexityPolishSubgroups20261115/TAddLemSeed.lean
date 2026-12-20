module

public import Papers.ComplexityPolishSubgroups20261115.TOstrovskiiDerivedOrder
public import Papers.ComplexityPolishSubgroups20261115.Helpers.JamesNuclearSeed

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set TopologicalSpace BorelHierarchy BidualImages
open scoped Ordinal

attribute [local instance] CanonicalModels.instDualAdd CanonicalModels.instDualNorm
  CanonicalModels.instDoubleDualAdd CanonicalModels.instDoubleDualNorm

set_option maxSynthPendingDepth 16 in
set_option backward.isDefEq.respectTransparency false in
/-- The nuclear seeds of every prescribed positive predecessor rank, on the
actual James sum with separable fourth dual. -/
-- @node: lem:add-lem-seed
lemma add_lem_seed :
    (∀ η : CountableOrdinal, 1 ≤ η.val →
      ∃ T : jamesDirectSum →L[ℝ] RealSequenceHilbert,
        Function.Injective T ∧ HasNuclearRepresentation T ∧
        IsPi RealSequenceHilbert (1 + η.val + 2) (range T) ∧
        ¬ IsPi RealSequenceHilbert (1 + η.val + 1) (range T)) ∧
    SeparableSpace (StrongDual ℝ (StrongDual ℝ (StrongDual ℝ (StrongDual ℝ jamesDirectSum)))) := by
  let : SeparableSpace jamesDirectSum := jamesDirectSum_separable
  exact james_nuclear_seed_of_ostrovskii (OstrovskiiDerivedOrder (E := jamesDirectSum))

end Papers.ComplexityPolishSubgroups20261115
