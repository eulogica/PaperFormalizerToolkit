module

public import Papers.DixmierSpectra260926319v2.Certificate.CollapseS2ProjectiveAction

@[expose] public section

noncomputable section

namespace Papers.DixmierSpectra260926319v2.Certificate.CollapseS2StrongContinuity

open Papers.DixmierSpectra260926319v2.Certificate.CollapseS2Conjugation
open Papers.DixmierSpectra260926319v2.Helpers.NormalStates
open Toolkit.Foundations.Operator.Schatten

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SecondCountableTopology H]

/-- Right multiplication by the inverse of a unitary sends a Hilbert--Schmidt rank-one
operator to the rank-one operator with the second vector carried forward by the unitary. -/
theorem rightMultiply_hsRankOne (hs : HilbertSchmidtIdeal H)
    (U : H ≃ₗᵢ[ℂ] H) (x η : H) :
    hs.rightMultiply (hsRankOne hs x η) (unitaryOperator U.symm) =
      hsRankOne hs x (U η) := by
  apply hs.injective
  ext z
  simp only [hs.rightMultiply_operator, hsRankOne_operator,
    ContinuousLinearMap.comp_apply, unitaryOperator,
    InnerProductSpace.rankOne_apply]
  change inner ℂ η (U.symm z) • x = inner ℂ (U η) z • x
  rw [← U.inner_map_map η (U.symm z), U.apply_symm_apply]

/-- Conjugation acts on a rank-one Hilbert--Schmidt operator by carrying both vectors
forward by the unitary. -/
theorem conjugationLinear_hsRankOne (hs : HilbertSchmidtIdeal H)
    (U : H ≃ₗᵢ[ℂ] H) (x η : H) :
    conjugationLinear hs U (hsRankOne hs x η) =
      hsRankOne hs (U x) (U η) := by
  rw [conjugationLinear_apply, rightMultiply_hsRankOne]
  simpa [unitaryOperator] using
    leftMultiply_hsRankOne hs (unitaryOperator U) x (U η)

end Papers.DixmierSpectra260926319v2.Certificate.CollapseS2StrongContinuity

end
