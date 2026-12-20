module

public import Toolkit.Foundations.Operator.HilbertWordGauge
public import Toolkit.Foundations.Operator.WordVectorCreation

/-!
# Word-length phases and coefficients

The length unitary scales arbitrary vector creation, by the norm
series of singleton creators. Coefficients commute with it on the
empty word and on each word beginning with a letter.
-/

@[expose] public section

noncomputable section

namespace Toolkit.Foundations.Operator

variable {I J A H : Type*} [DecidableEq I] [CStarAlgebra A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local notation "W" => WordHilbertSum I H

variable (e : H ≃ₗᵢ[ℂ] HilbertSumL2 J ℂ)
  (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
  (ρ : A →⋆ₐ[ℂ] (HilbertSumL2 I ℂ →L[ℂ] HilbertSumL2 I ℂ))

theorem wordGaugeEquiv_vectorCreation (z : ℂ) (hz : ‖z‖ = 1)
    (u : HilbertSumL2 I ℂ) (v : W) :
    wordGaugeEquiv z hz (wordVectorCreation e u v) =
      z • wordVectorCreation e u (wordGaugeEquiv z hz v) := by
  let U := wordGaugeEquiv (I := I) (H := H) z hz
  have hl := (U.toLinearIsometry.toContinuousLinearMap.comp
    (ContinuousLinearMap.apply ℂ W v)).hasSum (hasSum_wordVectorCreation e u)
  have hr := (z • ContinuousLinearMap.apply ℂ W (U v)).hasSum (hasSum_wordVectorCreation e u)
  change HasSum (fun i => U ((u i • wordCreation i) v)) (U (wordVectorCreation e u v)) at hl
  change HasSum (fun i => z • (u i • wordCreation i) (U v))
    (z • wordVectorCreation e u (U v)) at hr
  have ht : (fun i => U ((u i • wordCreation i) v)) =
      (fun i => z • (u i • wordCreation i) (U v)) := by
    funext i
    simp only [smul_apply, map_smul, U, wordGaugeEquiv_creation]
    exact smul_comm (u i) z _
  rw [ht] at hl
  exact hl.unique hr

theorem wordGaugeEquiv_coefficient (z : ℂ) (hz : ‖z‖ = 1) (a : A) (v : W) :
    wordGaugeEquiv z hz (wordCoefficientRepresentation e π ρ a v) =
      wordCoefficientRepresentation e π ρ a (wordGaugeEquiv z hz v) := by
  let U := wordGaugeEquiv (I := I) (H := H) z hz
  let T := U.toLinearIsometry.toContinuousLinearMap
  let P := wordCoefficientRepresentation e π ρ a
  have hc (i : I) (x : W) :
      P (wordCreation i x) = wordVectorCreation e (ρ a (lp.single 2 i 1)) x := by
    simpa only [P, wordVectorCreation_single, mul_apply_eq_comp] using DFunLike.congr_fun
      (wordCoefficientRepresentation_mul_vectorCreation e π ρ a
        (lp.single (E := fun _ : I => ℂ) 2 i 1)) x
  have h : T.comp P = P.comp T := by
    apply lp.ext_continuousLinearMap (p := 2) ENNReal.ofNat_ne_top
    intro w
    apply ContinuousLinearMap.ext
    intro x
    change U (P (lp.single (E := fun _ : List I => H) 2 w x)) =
      P (U (lp.single (E := fun _ : List I => H) 2 w x))
    cases w with
    | nil =>
      change U (P (wordEmptyEmbedding x)) = P (U (wordEmptyEmbedding x))
      simp only [U, P, wordCoefficientRepresentation_vacuum, wordGaugeEquiv_empty]
    | cons i w =>
      rw [← wordCreation_apply_single i w x, hc i]
      rw [show ∀ x : W, U (wordCreation i x) = z • wordCreation i (U x) from
          wordGaugeEquiv_creation z hz i]
      rw [map_smul, hc i]
      exact wordGaugeEquiv_vectorCreation e z hz _ _
  exact DFunLike.congr_fun h v

#print axioms wordGaugeEquiv_vectorCreation
#print axioms wordGaugeEquiv_coefficient

end Toolkit.Foundations.Operator