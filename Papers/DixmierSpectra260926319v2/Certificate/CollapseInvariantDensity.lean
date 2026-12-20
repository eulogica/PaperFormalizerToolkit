module

public import Toolkit.Foundations.Operator.Schatten
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseS2Conjugation

/-!
# The positive normal density of a nonzero Hilbert–Schmidt vector

The normalized vector has norm one. Its adjoint times itself is positive
trace class and has trace one. Its trace functional is a Hilbert–Schmidt
matrix coefficient of the adjoint vector. This gives a route to the
measurable evaluations needed before applying ergodicity.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Toolkit.Foundations.Operator.Schatten
open CollapseS2Conjugation
open scoped InnerProductSpace

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SecondCountableTopology H]

noncomputable def collapseNormalizeS2 (F : Schatten2 H) : Schatten2 H :=
  (‖F‖ : ℂ)⁻¹ • F

theorem collapseNormalizeS2_norm {F : Schatten2 H} (hF : F ≠ 0) :
    ‖collapseNormalizeS2 F‖ = 1 := by
  rw [collapseNormalizeS2, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg F)]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hF)

noncomputable def collapseDensityOfS2 (F : Schatten2 H) : Schatten1 H :=
  (traceData H).product ((hsData H).adjoint (collapseNormalizeS2 F)) (collapseNormalizeS2 F)

theorem collapseDensityOfS2_nonneg (F : Schatten2 H) :
    0 ≤ (traceData H).toOperator (collapseDensityOfS2 F) := by
  rw [collapseDensityOfS2, (traceData H).product_operator, (hsData H).adjoint_operator]
  change 0 ≤ star ((hsData H).toOperator (collapseNormalizeS2 F)) *
    (hsData H).toOperator (collapseNormalizeS2 F)
  exact star_mul_self_nonneg ((hsData H).toOperator (collapseNormalizeS2 F))

theorem collapseDensityOfS2_trace {F : Schatten2 H} (hF : F ≠ 0) :
    (traceData H).trace (collapseDensityOfS2 F) = 1 := by
  rw [collapseDensityOfS2, ← (traceData H).hilbertSchmidt_inner_trace]
  rw [inner_self_eq_norm_sq_to_K, collapseNormalizeS2_norm hF]
  simp

/-- For the density N†N, the vector that gives the same functional under
left multiplication is N†. The trace identity follows by cyclicity. -/
theorem collapseDensityOfS2_functional (F : Schatten2 H) (A : BoundedOperator H) :
    let N := collapseNormalizeS2 F
    (traceData H).trace ((traceData H).rightMultiply (collapseDensityOfS2 F) A) =
      inner ℂ ((hsData H).adjoint N) ((hsData H).leftMultiply A ((hsData H).adjoint N)) := by
  let N := collapseNormalizeS2 F
  let L := (hsData H).leftMultiply A ((hsData H).adjoint N)
  have hAdj : (hsData H).adjoint ((hsData H).adjoint N) = N := by
    apply (hsData H).injective
    rw [(hsData H).adjoint_operator, (hsData H).adjoint_operator, star_star]
  have hProducts :
      (traceData H).product L N = (traceData H).leftMultiply A (collapseDensityOfS2 F) := by
    apply (traceData H).injective
    rw [(traceData H).product_operator, (traceData H).leftMultiply_operator,
      collapseDensityOfS2, (traceData H).product_operator]
    change ((hsData H).toOperator ((hsData H).leftMultiply A ((hsData H).adjoint N))).comp
        ((hsData H).toOperator N) =
      A.comp (((hsData H).toOperator ((hsData H).adjoint N)).comp ((hsData H).toOperator N))
    rw [(hsData H).leftMultiply_operator] <;> rfl
  change _ = inner ℂ ((hsData H).adjoint N) L
  calc
    (traceData H).trace ((traceData H).rightMultiply (collapseDensityOfS2 F) A) =
        (traceData H).trace ((traceData H).leftMultiply A (collapseDensityOfS2 F)) :=
      ((traceData H).trace_bounded_cyclic A (collapseDensityOfS2 F)).symm
    _ = (traceData H).trace ((traceData H).product L N) := congrArg (traceData H).trace hProducts.symm
    _ = (traceData H).trace ((traceData H).product N L) := (traceData H).trace_product_cyclic L N
    _ = inner ℂ ((hsData H).adjoint N) L := by
      rw [(traceData H).hilbertSchmidt_inner_trace, hAdj]

private theorem conjugationLinear_operator (F : Schatten2 H) (U : H ≃ₗᵢ[ℂ] H) :
    (hsData H).toOperator (conjugationLinear (hsData H) U F) =
      U.conjStarAlgEquiv ((hsData H).toOperator F) := by
  rw [conjugationLinear_apply, (hsData H).leftMultiply_operator,
    (hsData H).rightMultiply_operator]
  ext x
  rfl

private theorem collapseNormalizeS2_conjugation (F : Schatten2 H) (U : H ≃ₗᵢ[ℂ] H) :
    collapseNormalizeS2 (conjugationLinear (hsData H) U F) =
      conjugationLinear (hsData H) U (collapseNormalizeS2 F) := by
  rw [collapseNormalizeS2, conjugationLinear_norm_map, collapseNormalizeS2, map_smul]

noncomputable def collapseConjugateDensity (S : Schatten1 H) (U : H ≃ₗᵢ[ℂ] H) : Schatten1 H :=
  (traceData H).leftMultiply (unitaryOperator U)
    ((traceData H).rightMultiply S (unitaryOperator U.symm))

private theorem collapseConjugateDensity_operator (S : Schatten1 H) (U : H ≃ₗᵢ[ℂ] H) :
    (traceData H).toOperator (collapseConjugateDensity S U) =
      U.conjStarAlgEquiv ((traceData H).toOperator S) := by
  rw [collapseConjugateDensity, (traceData H).leftMultiply_operator,
    (traceData H).rightMultiply_operator]
  ext x
  rfl

theorem collapseConjugateDensity_trace (S : Schatten1 H) (U : H ≃ₗᵢ[ℂ] H) :
    (traceData H).trace (collapseConjugateDensity S U) = (traceData H).trace S := by
  rw [collapseConjugateDensity, (traceData H).trace_bounded_cyclic]
  apply congrArg (traceData H).trace
  apply (traceData H).injective
  rw [(traceData H).rightMultiply_operator, (traceData H).rightMultiply_operator]
  ext x
  change (traceData H).toOperator S (U.symm (U x)) = (traceData H).toOperator S x
  rw [U.symm_apply_apply]

theorem collapseDensityOfS2_conjugation (F : Schatten2 H) (U : H ≃ₗᵢ[ℂ] H) :
    collapseDensityOfS2 (conjugationLinear (hsData H) U F) =
      collapseConjugateDensity (collapseDensityOfS2 F) U := by
  apply (traceData H).injective
  rw [collapseConjugateDensity_operator, collapseDensityOfS2, collapseDensityOfS2,
    (traceData H).product_operator, (traceData H).product_operator,
    collapseNormalizeS2_conjugation, (hsData H).adjoint_operator, (hsData H).adjoint_operator,
    conjugationLinear_operator]
  change star (U.conjStarAlgEquiv _) * U.conjStarAlgEquiv _ =
    U.conjStarAlgEquiv (star _ * _)
  rw [map_mul, map_star]

/-- Transport both the density and the represented observable across the
same unitary. The evaluated normal state is invariant. -/
theorem collapseDensityOfS2_covariant_evaluation (F : Schatten2 H)
    (U : H ≃ₗᵢ[ℂ] H) (A : BoundedOperator H) :
    (traceData H).trace
        ((traceData H).rightMultiply (collapseDensityOfS2 (conjugationLinear (hsData H) U F))
          (U.conjStarAlgEquiv A)) =
      (traceData H).trace ((traceData H).rightMultiply (collapseDensityOfS2 F) A) := by
  rw [collapseDensityOfS2_conjugation]
  have hRight :
      (traceData H).rightMultiply (collapseConjugateDensity (collapseDensityOfS2 F) U)
          (U.conjStarAlgEquiv A) =
        collapseConjugateDensity ((traceData H).rightMultiply (collapseDensityOfS2 F) A) U := by
    apply (traceData H).injective
    rw [(traceData H).rightMultiply_operator, collapseConjugateDensity_operator,
      collapseConjugateDensity_operator, (traceData H).rightMultiply_operator]
    change U.conjStarAlgEquiv _ * U.conjStarAlgEquiv A = U.conjStarAlgEquiv (_ * A)
    rw [map_mul]
  rw [hRight, collapseConjugateDensity_trace]

end Papers.DixmierSpectra260926319v2.Certificate
