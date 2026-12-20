module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.CompactHilbertCoordinates
public import Mathlib.Analysis.InnerProductSpace.Dual

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.BidualImages

open Function TopologicalSpace

/-- The real Hilbert model is reflexive under its canonical evaluation map.
Apply Riesz representation to the pullback of the bidual functional along
the Riesz isometry, then use symmetry of the real inner product. -/
theorem realSequenceHilbert_surjective_inclusionInDoubleDual :
    Surjective (NormedSpace.inclusionInDoubleDual ℝ RealSequenceHilbert) := by
  let e : RealSequenceHilbert ≃L[ℝ] StrongDual ℝ RealSequenceHilbert :=
    (InnerProductSpace.toDual ℝ RealSequenceHilbert).toContinuousLinearEquiv
  intro z
  let w : StrongDual ℝ RealSequenceHilbert := z.comp (e : _ →L[ℝ] _)
  obtain ⟨x, hx⟩ := e.surjective w
  refine ⟨x, ContinuousLinearMap.ext ?_⟩
  intro f
  obtain ⟨v, rfl⟩ := e.surjective f
  change e v x = z (e v)
  have hw := DFunLike.congr_fun hx v
  change e x v = z (e v) at hw
  rw [← hw]
  exact real_inner_comm x v

theorem realSequenceHilbert_separable_bidual : SeparableSpace (StrongBidual RealSequenceHilbert) := by
  let : SeparableSpace RealSequenceHilbert := realSequenceHilbert_separable
  exact realSequenceHilbert_surjective_inclusionInDoubleDual.denseRange.separableSpace
    (NormedSpace.inclusionInDoubleDual ℝ RealSequenceHilbert).continuous

end Papers.ComplexityPolishSubgroups20261115.BidualImages
