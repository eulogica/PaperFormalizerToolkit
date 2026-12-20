module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Complex.BigOperators
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseFiniteMatrixAverage

/-!
# Trace-norm contractivity of the matrix averages

The trace pairing turns the finite average into the adjoint of the
operator average with reversed sandwiches. The normalization of the
matrix units and the finite Cauchy–Schwarz inequality give the operator
norm estimate.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open InnerProductSpace
open scoped BigOperators
open Toolkit.Foundations.Operator.Schatten

universe u v

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SecondCountableTopology H]
variable {ι : Type v} [Fintype ι]

/-- The bounded-operator map adjoint to the finite trace-class average. -/
noncomputable def traceFiniteMatrixDualAverage (d : ℕ)
    (A : ι → BoundedOperator H) (B : BoundedOperator H) : BoundedOperator H :=
  ((d : ℂ)⁻¹) • ∑ i, star (A i) * B * A i

private theorem matrixAverage_unit_energy {d : ℕ} (A : ι → BoundedOperator H)
    (hA : (∑ i, star (A i) * A i) = (d : ℂ) • (1 : BoundedOperator H))
    (x : H) (hx : ‖x‖ = 1) :
    (∑ i, ‖A i x‖ ^ 2) = (d : ℝ) := by
  have hInner : (∑ i, inner ℂ (A i x) (A i x)) = (d : ℂ) := by
    calc
      (∑ i, inner ℂ (A i x) (A i x)) = ∑ i, inner ℂ x ((star (A i) * A i) x) := by
        apply Finset.sum_congr rfl
        intro i _
        change inner ℂ (A i x) (A i x) = inner ℂ x ((star (A i)) (A i x))
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
      _ = inner ℂ x ((∑ i, star (A i) * A i) x) := by rw [sum_apply, inner_sum]
      _ = (d : ℂ) := by simp [hA, inner_smul_right, inner_self_eq_norm_sq_to_K, hx]
  have hRe (i : ι) : (inner ℂ (A i x) (A i x)).re = ‖A i x‖ ^ 2 :=
    (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (A i x)).symm
  simpa only [Complex.re_sum, hRe, Complex.natCast_re] using congrArg Complex.re hInner

/-- The dual matrix average contracts the operator norm. -/
theorem norm_traceFiniteMatrixDualAverage_le {d : ℕ} (hd : d ≠ 0) (A : ι → BoundedOperator H)
    (hA : (∑ i, star (A i) * A i) = (d : ℂ) • (1 : BoundedOperator H))
    (B : BoundedOperator H) :
    ‖traceFiniteMatrixDualAverage d A B‖ ≤ ‖B‖ := by
  let S : BoundedOperator H := ∑ i, star (A i) * B * A i
  have hdR : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hS : ‖S‖ ≤ ‖B‖ * (d : ℝ) := by
    apply ContinuousLinearMap.opNorm_le_of_re_inner_le (mul_nonneg (norm_nonneg B) hdR)
    intro x y hx hy
    have hInner : inner ℂ (S x) y = ∑ i, inner ℂ (B (A i x)) (A i y) := by
      dsimp only [S]
      rw [sum_apply, sum_inner]
      apply Finset.sum_congr rfl
      intro i _
      change inner ℂ ((star (A i)) (B (A i x))) y = _
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    have hCS : (∑ i, ‖A i x‖ * ‖A i y‖) ≤ (d : ℝ) := by
      have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
        (fun i => ‖A i x‖) (fun i => ‖A i y‖)
      rw [matrixAverage_unit_energy A hA x hx, matrixAverage_unit_energy A hA y hy,
        Real.mul_self_sqrt hdR] at h
      exact h
    calc
      (inner ℂ (S x) y).re ≤ ‖inner ℂ (S x) y‖ := Complex.re_le_norm _
      _ ≤ ∑ i, ‖inner ℂ (B (A i x)) (A i y)‖ := by rw [hInner]; exact norm_sum_le _ _
      _ ≤ ‖B‖ * ∑ i, ‖A i x‖ * ‖A i y‖ := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i _
        calc
          ‖inner ℂ (B (A i x)) (A i y)‖ ≤ ‖B (A i x)‖ * ‖A i y‖ := norm_inner_le_norm _ _
          _ ≤ (‖B‖ * ‖A i x‖) * ‖A i y‖ :=
            mul_le_mul_of_nonneg_right (B.le_opNorm _) (norm_nonneg _)
          _ = _ := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hCS (norm_nonneg B)
  change ‖((d : ℂ)⁻¹) • S‖ ≤ ‖B‖
  rw [norm_smul, norm_inv, Complex.norm_natCast]
  calc
    (d : ℝ)⁻¹ * ‖S‖ ≤ (d : ℝ)⁻¹ * (‖B‖ * (d : ℝ)) :=
      mul_le_mul_of_nonneg_left hS (inv_nonneg.mpr hdR)
    _ = ‖B‖ := by
      rw [mul_comm ‖B‖ (d : ℝ), ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hd), one_mul]

theorem trace_pair_sandwich (A B : BoundedOperator H) (T : Schatten1 H) :
    (traceData H).trace ((traceData H).rightMultiply (traceSandwich A (star A) T) B) =
      (traceData H).trace ((traceData H).rightMultiply T (star A * B * A)) := by
  have hL : (traceData H).rightMultiply (traceSandwich A (star A) T) B =
      (traceData H).leftMultiply A ((traceData H).rightMultiply T (star A * B)) := by
    apply (traceData H).injective
    rw [(traceData H).rightMultiply_operator, traceSandwich_operator,
      (traceData H).leftMultiply_operator, (traceData H).rightMultiply_operator] <;> rfl
  rw [hL, (traceData H).trace_bounded_cyclic]
  apply congrArg (traceData H).trace
  apply (traceData H).injective
  simp only [(traceData H).rightMultiply_operator] <;> rfl

/-- The finite operator average and finite trace-class average are joined by the trace pairing. -/
theorem trace_pair_finiteMatrixAverage (d : ℕ) (A : ι → BoundedOperator H)
    (B : BoundedOperator H) (T : Schatten1 H) :
    (traceData H).trace ((traceData H).rightMultiply (traceFiniteMatrixAverage d A T) B) =
      (traceData H).trace ((traceData H).rightMultiply T (traceFiniteMatrixDualAverage d A B)) := by
  let c := ((d : ℂ)⁻¹)
  have hL : (traceData H).rightMultiply (traceFiniteMatrixAverage d A T) B =
      c • ∑ i, (traceData H).rightMultiply (traceSandwich (A i) (star (A i)) T) B := by
    apply (traceData H).injective
    simp only [traceFiniteMatrixAverage, ContinuousLinearMap.smul_apply, sum_apply,
      traceSandwichCLM_apply, (traceData H).rightMultiply_operator, map_smul, map_sum]
    apply ContinuousLinearMap.ext
    intro x
    simp [c, ContinuousLinearMap.comp_apply]
  have hR : (traceData H).rightMultiply T (traceFiniteMatrixDualAverage d A B) =
      c • ∑ i, (traceData H).rightMultiply T (star (A i) * B * A i) := by
    apply (traceData H).injective
    simp only [traceFiniteMatrixDualAverage, (traceData H).rightMultiply_operator, map_smul, map_sum]
    apply ContinuousLinearMap.ext
    intro x
    simp [c, ContinuousLinearMap.comp_apply]
  simp only [hL, hR, map_smul, map_sum, trace_pair_sandwich]

/-- The normalized finite matrix average contracts the S₁ norm. -/
theorem norm_traceFiniteMatrixAverage_le {d : ℕ} (hd : d ≠ 0) (A : ι → BoundedOperator H)
    (hA : (∑ i, star (A i) * A i) = (d : ℂ) • (1 : BoundedOperator H))
    (T : Schatten1 H) :
    ‖traceFiniteMatrixAverage d A T‖ ≤ ‖T‖ := by
  let P := (palmer_theorem_9_1_39 H).pairing
  refine NormedSpace.norm_le_dual_bound ℂ _ (norm_nonneg T) ?_
  intro f
  obtain ⟨B, rfl⟩ := (palmer_theorem_9_1_39 H).pairing_surjective f
  have hPair (D : BoundedOperator H) (V : Schatten1 H) :
      P D V = (traceData H).trace ((traceData H).rightMultiply V D) :=
    (palmer_theorem_9_1_39 H).pairing_eq D V
  have hEq : P B (traceFiniteMatrixAverage d A T) = P (traceFiniteMatrixDualAverage d A B) T := by
    simpa only [hPair] using trace_pair_finiteMatrixAverage d A B T
  rw [hEq]
  calc
    ‖P (traceFiniteMatrixDualAverage d A B) T‖ ≤
        ‖P (traceFiniteMatrixDualAverage d A B)‖ * ‖T‖ :=
      (P (traceFiniteMatrixDualAverage d A B)).le_opNorm T
    _ = ‖T‖ * ‖traceFiniteMatrixDualAverage d A B‖ := by rw [P.norm_map, mul_comm]
    _ ≤ ‖T‖ * ‖B‖ :=
      mul_le_mul_of_nonneg_left (norm_traceFiniteMatrixDualAverage_le hd A hA B) (norm_nonneg T)
    _ = ‖T‖ * ‖P B‖ := by rw [P.norm_map]

end Papers.DixmierSpectra260926319v2.Certificate
