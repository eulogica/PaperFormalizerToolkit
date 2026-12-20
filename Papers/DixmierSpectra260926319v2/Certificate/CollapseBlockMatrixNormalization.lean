module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.LinearAlgebra.Pi
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseRepresentedMatrixInvariance

/-!
# Normalization for finite direct sums of matrix algebras

For a block of dimension `k r`, use matrix units divided by its square
root. The adjoint products sum to the identity of the whole represented
algebra. This gives positivity, trace preservation on unit-vector
densities, and trace-norm contractivity for the block average.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open scoped BigOperators CStarAlgebra
open Toolkit.Foundations.Operator.Schatten

universe u v

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SecondCountableTopology H]
variable {R : Type v} [Fintype R] [DecidableEq R]

abbrev FiniteMatrixBlocks (k : R → ℕ) :=
  (r : R) → Matrix (Fin (k r)) (Fin (k r)) ℂ

abbrev MatrixBlockIndex (k : R → ℕ) :=
  Σ r : R, Fin (k r) × Fin (k r)

noncomputable def blockInverseRoot (d : ℕ) : ℂ :=
  (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ)

private theorem blockInverseRoot_star_mul (d : ℕ) :
    star (blockInverseRoot d) * blockInverseRoot d = (d : ℂ)⁻¹ := by
  rw [blockInverseRoot, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    ← mul_inv_rev, Real.mul_self_sqrt (Nat.cast_nonneg d), Complex.ofReal_inv,
    Complex.ofReal_natCast]

/-- A represented matrix unit scaled by the inverse square root of its
own block dimension. -/
noncomputable def normalizedBlockMatrixUnit {k : R → ℕ}
    (π : FiniteMatrixBlocks k →⋆ₐ[ℂ] BoundedOperator H) (p : MatrixBlockIndex k) :
    BoundedOperator H :=
  blockInverseRoot (k p.1) • π (Pi.single p.1 (Matrix.single p.2.1 p.2.2 1))

theorem normalizedBlockMatrixUnit_normalization {k : R → ℕ}
    (hk : ∀ r, k r ≠ 0) (π : FiniteMatrixBlocks k →⋆ₐ[ℂ] BoundedOperator H) :
    (∑ p : MatrixBlockIndex k,
      star (normalizedBlockMatrixUnit π p) * normalizedBlockMatrixUnit π p) = 1 := by
  have hTerm (r : R) (i j : Fin (k r)) :
      star (normalizedBlockMatrixUnit π ⟨r, (i, j)⟩) *
        normalizedBlockMatrixUnit π ⟨r, (i, j)⟩ =
      ((k r : ℂ)⁻¹) • π (Pi.single r (Matrix.single j j 1)) := by
    have hStar : star (Matrix.single i j (1 : ℂ)) = Matrix.single j i 1 := by
      change (Matrix.single i j (1 : ℂ)).conjTranspose = Matrix.single j i 1
      rw [Matrix.conjTranspose_single, star_one]
    change
      star (blockInverseRoot (k r) • π (Pi.single r (Matrix.single i j 1))) *
        (blockInverseRoot (k r) • π (Pi.single r (Matrix.single i j 1))) = _
    rw [star_smul, smul_mul_assoc, mul_smul_comm, smul_smul, blockInverseRoot_star_mul,
      ← map_star, ← Pi.single_star, hStar, ← map_mul, ← Pi.single_mul,
      Matrix.single_mul_single_same, one_mul]
  have hDiag (r : R) :
      (∑ j : Fin (k r), π (Pi.single r (Matrix.single j j 1))) = π (Pi.single r 1) := by
    rw [← map_sum]
    change π (∑ j : Fin (k r), LinearMap.single ℂ
      (fun r => Matrix (Fin (k r)) (Fin (k r)) ℂ) r (Matrix.single j j 1)) = _
    rw [← map_sum, Matrix.sum_single_one] <;> rfl
  have hInner (r : R) (i : Fin (k r)) :
      (∑ j : Fin (k r), star (normalizedBlockMatrixUnit π ⟨r, (i, j)⟩) *
          normalizedBlockMatrixUnit π ⟨r, (i, j)⟩) =
        ((k r : ℂ)⁻¹) • π (Pi.single r 1) := by
    simp_rw [hTerm r]
    rw [← Finset.smul_sum, hDiag r]
  have hBlock (r : R) :
      (∑ p : Fin (k r) × Fin (k r),
        star (normalizedBlockMatrixUnit π ⟨r, p⟩) *
          normalizedBlockMatrixUnit π ⟨r, p⟩) = π (Pi.single r 1) := by
    rw [Fintype.sum_prod_type]
    simp only [hInner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (hk r)),
      one_smul]
  rw [Fintype.sum_sigma]
  simp only [hBlock, ← map_sum]
  have hOne : (∑ r : R, Pi.single r (1 : Matrix (Fin (k r)) (Fin (k r)) ℂ)) =
      (1 : FiniteMatrixBlocks k) := LinearMap.sum_single_apply _ (1 : FiniteMatrixBlocks k)
  rw [hOne, map_one]

/-- The trace-class average attached to a represented finite product of
full matrix algebras. -/
noncomputable def representedBlockMatrixAverage {k : R → ℕ}
    (π : FiniteMatrixBlocks k →⋆ₐ[ℂ] BoundedOperator H) :
    Schatten1 H →L[ℂ] Schatten1 H :=
  traceFiniteMatrixAverage 1 (normalizedBlockMatrixUnit π)

theorem norm_representedBlockMatrixAverage_le {k : R → ℕ}
    (hk : ∀ r, k r ≠ 0) (π : FiniteMatrixBlocks k →⋆ₐ[ℂ] BoundedOperator H)
    (T : Schatten1 H) : ‖representedBlockMatrixAverage π T‖ ≤ ‖T‖ :=
  norm_traceFiniteMatrixAverage_le (d := 1) (by decide) _
    (by simpa using normalizedBlockMatrixUnit_normalization hk π) T

theorem representedBlockMatrixAverage_rankOne_trace {k : R → ℕ}
    (hk : ∀ r, k r ≠ 0) (π : FiniteMatrixBlocks k →⋆ₐ[ℂ] BoundedOperator H)
    {e : H} (he : ‖e‖ = 1) :
    (traceData H).trace (representedBlockMatrixAverage π (collapseRankOneDensity e)) =
      (traceData H).trace (collapseRankOneDensity e) :=
  traceFiniteMatrixAverage_rankOne_trace (d := 1) (by decide) _
    (by simpa using normalizedBlockMatrixUnit_normalization hk π) he

theorem representedBlockMatrixAverage_rankOne_nonneg {k : R → ℕ}
    (π : FiniteMatrixBlocks k →⋆ₐ[ℂ] BoundedOperator H) {e : H} (he : ‖e‖ = 1) :
    0 ≤ (traceData H).toOperator (representedBlockMatrixAverage π (collapseRankOneDensity e)) :=
  traceFiniteMatrixAverage_rankOne_nonneg 1 _ he

end Papers.DixmierSpectra260926319v2.Certificate
