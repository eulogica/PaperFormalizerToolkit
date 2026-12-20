module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Data.Matrix.Basis
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseFiniteMatrixAverage

/-!
# Averages of represented matrix units

The CAR stages have sizes `2 ^ n`. The construction here works for a
unital star representation of any full complex matrix algebra. The
normalizing constant is computed from the actual matrix units.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open scoped BigOperators CStarAlgebra
open Toolkit.Foundations.Operator.Schatten

universe u v

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SecondCountableTopology H]

variable {d : ℕ}

/-- The operator family obtained from the standard matrix units. -/
noncomputable def representedMatrixUnit
    (π : Matrix (Fin d) (Fin d) ℂ →⋆ₐ[ℂ] BoundedOperator H)
    (p : Fin d × Fin d) : BoundedOperator H :=
  π (Matrix.single p.1 p.2 1)

theorem representedMatrixUnit_star
    (π : Matrix (Fin d) (Fin d) ℂ →⋆ₐ[ℂ] BoundedOperator H) (i j : Fin d) :
    star (representedMatrixUnit π (i, j)) = representedMatrixUnit π (j, i) := by
  have h : star (Matrix.single i j (1 : ℂ)) = Matrix.single j i 1 := by
    change (Matrix.single i j (1 : ℂ)).conjTranspose = Matrix.single j i 1
    rw [Matrix.conjTranspose_single, star_one]
  unfold representedMatrixUnit
  rw [← map_star, h]

theorem representedMatrixUnit_normalization
    (π : Matrix (Fin d) (Fin d) ℂ →⋆ₐ[ℂ] BoundedOperator H) :
    (∑ p : Fin d × Fin d, star (representedMatrixUnit π p) * representedMatrixUnit π p) =
      (d : ℂ) • (1 : BoundedOperator H) := by
  have hProduct (i j : Fin d) :
      star (representedMatrixUnit π (i, j)) * representedMatrixUnit π (i, j) =
        π (Matrix.single j j (1 : ℂ)) := by
    rw [representedMatrixUnit_star]
    unfold representedMatrixUnit
    rw [← map_mul, Matrix.single_mul_single_same, one_mul]
  have hDiag : (∑ j : Fin d, π (Matrix.single j j (1 : ℂ))) = 1 := by
    rw [← map_sum, Matrix.sum_single_one, map_one]
  rw [Fintype.sum_prod_type]
  simp_rw [hProduct, hDiag]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]

/-- The trace-class average for a single full matrix algebra, as in the CAR stages. -/
noncomputable def representedMatrixAverage
    (π : Matrix (Fin d) (Fin d) ℂ →⋆ₐ[ℂ] BoundedOperator H) :
    Schatten1 H →L[ℂ] Schatten1 H :=
  traceFiniteMatrixAverage d (representedMatrixUnit π)

theorem representedMatrixAverage_rankOne_trace (hd : d ≠ 0)
    (π : Matrix (Fin d) (Fin d) ℂ →⋆ₐ[ℂ] BoundedOperator H) {e : H} (he : ‖e‖ = 1) :
    (traceData H).trace (representedMatrixAverage π (collapseRankOneDensity e)) =
      (traceData H).trace (collapseRankOneDensity e) :=
  traceFiniteMatrixAverage_rankOne_trace hd _
    (representedMatrixUnit_normalization π) he

private theorem traceConjugate_operator (T : Schatten1 H) (U : H ≃ₗᵢ[ℂ] H) :
    (traceData H).toOperator (collapseConjugateDensity T U) =
      U.conjStarAlgEquiv ((traceData H).toOperator T) := by
  rw [collapseConjugateDensity, (traceData H).leftMultiply_operator,
    (traceData H).rightMultiply_operator]
  ext x
  rfl

private theorem traceSandwich_conjugate (A B : BoundedOperator H) (T : Schatten1 H)
    (U : H ≃ₗᵢ[ℂ] H) :
    traceSandwich (U.conjStarAlgEquiv A) (U.conjStarAlgEquiv B) (collapseConjugateDensity T U) =
      collapseConjugateDensity (traceSandwich A B T) U := by
  apply (traceData H).injective
  rw [traceSandwich_operator, traceConjugate_operator, traceConjugate_operator,
    traceSandwich_operator]
  change U.conjStarAlgEquiv A *
      (U.conjStarAlgEquiv ((traceData H).toOperator T) * U.conjStarAlgEquiv B) =
    U.conjStarAlgEquiv (A * ((traceData H).toOperator T * B))
  rw [map_mul, map_mul]

private theorem traceConjugate_smul_sum {ι : Type v} [Fintype ι] (c : ℂ)
    (g : ι → Schatten1 H) (U : H ≃ₗᵢ[ℂ] H) :
    collapseConjugateDensity (c • ∑ i, g i) U = c • ∑ i, collapseConjugateDensity (g i) U := by
  apply (traceData H).injective
  simp only [traceConjugate_operator, map_smul, map_sum]

/-- Transporting the represented operators and the density by the same
unitary transports the entire finite average. -/
theorem traceFiniteMatrixAverage_natural {ι : Type v} [Fintype ι]
    (d : ℕ) (A : ι → BoundedOperator H) (T : Schatten1 H) (U : H ≃ₗᵢ[ℂ] H) :
    traceFiniteMatrixAverage d (fun i => U.conjStarAlgEquiv (A i))
        (collapseConjugateDensity T U) =
      collapseConjugateDensity (traceFiniteMatrixAverage d A T) U := by
  simp only [traceFiniteMatrixAverage, ContinuousLinearMap.smul_apply, sum_apply,
    traceSandwichCLM_apply, ← map_star (U.conjStarAlgEquiv : BoundedOperator H ≃⋆ₐ[ℂ] BoundedOperator H),
    traceSandwich_conjugate, traceConjugate_smul_sum]

/-- An intertwiner of the matrix representations gives the naturality
needed for the field of CAR-stage averages. -/
theorem representedMatrixAverage_natural
    (π ρ : Matrix (Fin d) (Fin d) ℂ →⋆ₐ[ℂ] BoundedOperator H)
    (T : Schatten1 H) (U : H ≃ₗᵢ[ℂ] H)
    (hU : ∀ b, ρ b = U.conjStarAlgEquiv (π b)) :
    representedMatrixAverage ρ (collapseConjugateDensity T U) =
      collapseConjugateDensity (representedMatrixAverage π T) U := by
  have hA : representedMatrixUnit ρ = fun i => U.conjStarAlgEquiv (representedMatrixUnit π i) := by
    funext i
    exact hU _
  rw [representedMatrixAverage, representedMatrixAverage, hA]
  exact traceFiniteMatrixAverage_natural d _ T U

end Papers.DixmierSpectra260926319v2.Certificate
