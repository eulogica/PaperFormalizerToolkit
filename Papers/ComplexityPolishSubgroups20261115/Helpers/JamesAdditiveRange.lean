module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.JamesNuclearSeed
public import Papers.ComplexityPolishSubgroups20261115.TAddPropExtension

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open TopologicalSpace CanonicalModels BidualImages

attribute [local instance] CanonicalModels.instDualAdd CanonicalModels.instDualNorm
  CanonicalModels.instDoubleDualAdd CanonicalModels.instDoubleDualNorm

/-- A nuclear representation is a limit in operator norm of compact
finite-rank maps. -/
theorem isCompactOperator_of_nuclearRepresentation {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {T : E →L[ℝ] RealSequenceHilbert}
    (hT : HasNuclearRepresentation T) : IsCompactOperator T := by
  obtain ⟨f, y, _, hSum⟩ := hT
  apply isCompactOperator_of_tendsto hSum
  apply Filter.Eventually.of_forall
  intro s
  change (∑ n ∈ s, (f n).smulRight (y n)) ∈ compactOperator (RingHom.id ℝ) E RealSequenceHilbert
  apply Submodule.sum_mem
  intro n _
  exact (isCompactOperator_of_locallyCompactSpace_dom (f n)).clm_comp
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (y n))

set_option maxSynthPendingDepth 16 in
set_option backward.isDefEq.respectTransparency false in
/-- The positive-predecessor branch of the additive range construction,
with the exact adjacent-stage source assertion explicit. -/
theorem exists_james_additive_extension_of_ostrovskii
    (hO : OstrovskiiAdjacentStageStatement jamesDirectSum) (η : CountableOrdinal) (hη : 1 ≤ η.val) :
    ∃ T : jamesDirectSum →L[ℝ] RealSequenceHilbert, HasNuclearRepresentation T ∧
      Nonempty (CompactOperatorAdditiveExtension T η) := by
  let : SeparableSpace RealSequenceHilbert := realSequenceHilbert_separable
  let : BanachTree.FrechetSpace RealSequenceHilbert := realBanachFrechet RealSequenceHilbert
  let : PolynormableSpace ℝ RealSequenceHilbert := LocallyConvexSpace.toPolynormableSpace
  obtain ⟨hSeeds, hDual4⟩ := james_nuclear_seed_of_ostrovskii hO
  let : SeparableSpace (StrongBidual (StrongBidual jamesDirectSum)) := hDual4
  obtain ⟨T, hInjective, hNuclear, hPi, hLow⟩ := hSeeds η hη
  exact ⟨T, hNuclear,
    add_prop_extension T hInjective (isCompactOperator_of_nuclearRepresentation hNuclear) η hη hPi hLow⟩

end Papers.ComplexityPolishSubgroups20261115
