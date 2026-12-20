module

public import Toolkit.Foundations.Operator.HilbertWordCoefficientNaturality

/-!
# Pointwise Hilbert-space isometries on word sums

A coordinatewise operator on the word sum is an isometry, or a
surjection, exactly when its coefficient operator has that property.
The empty word detects both converse implications.
-/

@[expose] public section

noncomputable section

namespace Toolkit.Foundations.Operator

variable {I H K : Type*} [DecidableEq I]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem norm_wordEmptyEmbedding (x : H) :
    ‖wordEmptyEmbedding (I := I) x‖ = ‖x‖ := by
  simp only [wordEmptyEmbedding, lp.singleContinuousLinearMap_apply]
  exact lp.norm_single (E := fun _ : List I => H) (p := 2) (by norm_num) [] x

theorem isometry_of_wordPointwise (R : H →L[ℂ] K)
    (h : Isometry (wordPointwise (I := I) R)) : Isometry R := by
  apply AddMonoidHomClass.isometry_of_norm
  intro x
  have hx := h.norm_map_of_map_zero (map_zero (wordPointwise (I := I) R))
    (wordEmptyEmbedding (I := I) x)
  simpa only [wordPointwise_empty, norm_wordEmptyEmbedding] using hx

theorem surjective_of_wordPointwise (R : H →L[ℂ] K)
    (h : Function.Surjective (wordPointwise (I := I) R)) :
    Function.Surjective R := by
  intro y
  obtain ⟨v, hv⟩ := h (wordEmptyEmbedding (I := I) y)
  refine ⟨v [], ?_⟩
  have hy := congrArg (fun w : WordHilbertSum I K => w []) hv
  simpa only [wordPointwise_apply, wordEmptyEmbedding, lp.singleContinuousLinearMap_apply,
    lp.single_apply_self] using hy

/-- The coefficient isometric equivalence recovered from a pointwise equivalence. -/
def wordPointwiseVacuumEquiv (R : H →L[ℂ] K)
    (hI : Isometry (wordPointwise (I := I) R))
    (hS : Function.Surjective (wordPointwise (I := I) R)) : H ≃ₗᵢ[ℂ] K :=
  LinearIsometryEquiv.ofSurjective
    ⟨R.toLinearMap, (isometry_of_wordPointwise R hI).norm_map_of_map_zero (map_zero R)⟩
    (surjective_of_wordPointwise R hS)

@[simp]
theorem wordPointwiseVacuumEquiv_apply (R : H →L[ℂ] K)
    (hI : Isometry (wordPointwise (I := I) R))
    (hS : Function.Surjective (wordPointwise (I := I) R)) (x : H) :
    wordPointwiseVacuumEquiv R hI hS x = R x := by
  rw [wordPointwiseVacuumEquiv, LinearIsometryEquiv.coe_ofSurjective] <;> rfl

/-- Amplify a Hilbert-space isometric equivalence on every word. -/
def wordPointwiseEquiv (e : H ≃ₗᵢ[ℂ] K) : WordHilbertSum I H ≃ₗᵢ[ℂ] WordHilbertSum I K :=
  l2AmplifyEquiv (List I) e

theorem wordPointwiseEquiv_apply (e : H ≃ₗᵢ[ℂ] K) (v : WordHilbertSum I H) :
    wordPointwiseEquiv e v = wordPointwise e.toLinearIsometry.toContinuousLinearMap v := rfl

#print axioms wordPointwiseVacuumEquiv
#print axioms wordPointwiseEquiv_apply

end Toolkit.Foundations.Operator

