module

public import Toolkit.Foundations.Operator.HilbertSumOperators
public import Toolkit.Foundations.Operator.L2ProductIndex
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# The leading-letter representation on nonempty words

Decompose each nonempty word into a letter and its remaining word.
After expanding the Hilbert coefficient space in an orthonormal basis,
the leading-letter representation acts on the letter coordinate.
-/

@[expose] public section

noncomputable section

namespace Toolkit.Foundations.Operator

variable {I J H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local notation "L2" => HilbertSumL2

def wordLeadingCoordinateEquiv (e : H ≃ₗᵢ[ℂ] L2 J ℂ) :
    L2 (I × List I) H ≃ₗᵢ[ℂ] L2 (List I) (L2 J (L2 I ℂ)) :=
  (l2ProductIndexEquiv.symm.trans l2TransposeEquiv).trans
    (l2AmplifyEquiv (List I) ((l2AmplifyEquiv I e).trans l2TransposeEquiv))

@[simp]
theorem wordLeadingCoordinateEquiv_apply (e : H ≃ₗᵢ[ℂ] L2 J ℂ)
    (v : L2 (I × List I) H) (w : List I) (j : J) (i : I) :
    wordLeadingCoordinateEquiv e v w j i = e (v (i, w)) j := rfl

variable {A : Type*} [CStarAlgebra A]

set_option synthInstance.maxHeartbeats 120000 in
-- Three nested Hilbert sums require additional instance synthesis.
/-- Amplify the scalar letter representation over the remaining words
and the Hilbert coefficient coordinates. -/
def wordLeadingRepresentation (e : H ≃ₗᵢ[ℂ] L2 J ℂ)
    (ρ : A →⋆ₐ[ℂ] (L2 I ℂ →L[ℂ] L2 I ℂ)) :
    A →⋆ₐ[ℂ] (L2 (I × List I) H →L[ℂ] L2 (I × List I) H) :=
  let ampBasis := l2AmplifyStarAlgHom (E := L2 I ℂ) J
  let ampWords := l2AmplifyStarAlgHom (E := L2 J (L2 I ℂ)) (List I)
  let transport := (wordLeadingCoordinateEquiv (I := I) e).conjStarAlgEquiv.symm.toStarAlgHom
  transport.comp (ampWords.comp (ampBasis.comp ρ))

set_option synthInstance.maxHeartbeats 120000 in
-- Elaborate the same nested Hilbert-space instances in the coordinate formula.
theorem wordLeadingRepresentation_apply (e : H ≃ₗᵢ[ℂ] L2 J ℂ)
    (ρ : A →⋆ₐ[ℂ] (L2 I ℂ →L[ℂ] L2 I ℂ)) (a : A)
    (v : L2 (I × List I) H) (w : List I) (j : J) :
    wordLeadingCoordinateEquiv e (wordLeadingRepresentation e ρ a v) w j =
      ρ a (wordLeadingCoordinateEquiv e v w j) := by
  let F := wordLeadingCoordinateEquiv (I := I) e
  let R := l2Amplify (List I) (l2Amplify J (ρ a))
  change F (F.conjStarAlgEquiv.symm R v) w j = ρ a (F v w j)
  rw [LinearIsometryEquiv.symm_conjStarAlgEquiv_apply_apply, F.apply_symm_apply] <;> rfl

#print axioms wordLeadingRepresentation_apply

end Toolkit.Foundations.Operator
