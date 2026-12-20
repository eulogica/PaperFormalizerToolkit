module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.JamesSumNonquasireflexive
public import Papers.ComplexityPolishSubgroups20261115.Helpers.JamesSumDualIterated
public import Papers.ComplexityPolishSubgroups20261115.Helpers.NuclearAdjacentStageSeed

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set TopologicalSpace BorelHierarchy BidualImages James JamesSumDual
open scoped Ordinal

attribute [local instance] CanonicalModels.instDualAdd CanonicalModels.instDualNorm
  CanonicalModels.instDoubleDualAdd CanonicalModels.instDoubleDualNorm

/-- The manuscript's James sum is separable in its original square-summable norm. -/
theorem jamesDirectSum_separable : SeparableSpace jamesDirectSum := by
  let : ∀ _ : ℕ+, SeparableSpace JamesSpace := fun _ ↦ james_duals_separable.1
  exact separableSpace_lpTwo

set_option maxSynthPendingDepth 16 in
set_option backward.isDefEq.respectTransparency false in
/-- Lemma 12.10 with the exact published adjacent-stage existence assertion
as an explicit premise until the source registration is accepted. -/
theorem james_nuclear_seed_of_ostrovskii (hO : OstrovskiiAdjacentStageStatement jamesDirectSum) :
    (∀ η : CountableOrdinal, 1 ≤ η.val →
      ∃ T : jamesDirectSum →L[ℝ] RealSequenceHilbert, Function.Injective T ∧ HasNuclearRepresentation T ∧
        IsPi RealSequenceHilbert (1 + η.val + 2) (range T) ∧
        ¬ IsPi RealSequenceHilbert (1 + η.val + 1) (range T)) ∧
    SeparableSpace (StrongDual ℝ (StrongDual ℝ (StrongDual ℝ (StrongDual ℝ jamesDirectSum)))) := by
  let : SeparableSpace jamesDirectSum := jamesDirectSum_separable
  let : SeparableSpace (StrongDual ℝ jamesDirectSum) := jamesDirectSum_separable_firstDual
  refine ⟨?_, jamesDirectSum_separable_fourthDual⟩
  intro η hη
  obtain ⟨Γ, hProper, hFull⟩ := hO jamesDirectSum_not_finiteDimensional_bidual_quotient η
  exact exists_nuclear_seed_of_adjacent_stages Γ η hη hProper hFull

end Papers.ComplexityPolishSubgroups20261115
