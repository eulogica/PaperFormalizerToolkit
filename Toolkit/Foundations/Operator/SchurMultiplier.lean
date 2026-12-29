module

public import Toolkit.Foundations.Operator.MatrixOperatorPositivity
public import Toolkit.Foundations.Operator.LocalKernels
public import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Schur multiplication of operator matrices

The entrywise product of an operator matrix with a real positive semidefinite matrix which is one on
the diagonal does not have a larger norm. Indeed, if k = BᵀB, then the product is the sum over l of
the matrices D(l) M D(l) for the diagonal matrices D(l) with entries B(l, s), and the squares of the
matrices D(l) add up to the identity. -/

@[expose] public section

namespace Toolkit.Foundations.Operator

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {n : Type*} [Fintype n]

/-- **Schur multiplication is contractive**: for [a positive semidefinite matrix k](hyp:hk) with
[ones on the diagonal](hyp:h1), [the entrywise product of an operator matrix with k has at most the
norm of the operator matrix](goal). -/
theorem norm_schurMul_le {k : Matrix n n ℝ} (hk : k.PosSemidef) (h1 : ∀ s, k s s = 1)
    (M : CStarMatrix n n (E →L[ℂ] E)) :
    ‖matrixOperatorFun (CStarMatrix.ofMatrix fun s t ↦ (k s t : ℂ) • M s t)‖ ≤
      ‖matrixOperatorFun M‖ := by
  classical
  obtain ⟨m, B, hB⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hk
  have hkB (s t : n) : (k s t : ℂ) = ∑ l, (B l s : ℂ) * (B l t : ℂ) := by
    rw [hB, Matrix.sum_apply]
    push_cast
    exact Finset.sum_congr rfl fun l _ ↦ by rw [Matrix.vecMulVec_apply]; simp
  let c (ξ : PiLp 2 (fun _ : n ↦ E)) (l : Fin m) : PiLp 2 (fun _ : n ↦ E) :=
    WithLp.toLp 2 fun t ↦ (B l t : ℂ) • ξ t
  have hc (ξ : PiLp 2 (fun _ : n ↦ E)) : ∑ l, ‖c ξ l‖ ^ 2 = ‖ξ‖ ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2, c, norm_smul, mul_pow]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← Finset.sum_mul]
    have h2 : ∑ l, ‖(B l t : ℂ)‖ ^ 2 = 1 := by
      have h3 := h1 t
      rw [hB, Matrix.sum_apply] at h3
      rw [← h3]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, sq, Matrix.vecMulVec_apply]
      rfl
    rw [h2, one_mul]
  set T := matrixOperatorFun M
  set T' := matrixOperatorFun (CStarMatrix.ofMatrix fun s t ↦ (k s t : ℂ) • M s t)
  have hin (η ξ : PiLp 2 (fun _ : n ↦ E)) : ⟪η, T' ξ⟫_ℂ = ∑ l, ⟪c η l, T (c ξ l)⟫_ℂ := by
    simp only [T, T', inner_matrixOperatorFun]
    rw [Finset.sum_comm (s := Finset.univ (α := Fin m))]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_comm (s := Finset.univ (α := Fin m))]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    change ⟪η _, ((k _ _ : ℂ) • M _ _) (ξ _)⟫_ℂ =
      ∑ l, ⟪(B l _ : ℂ) • η _, M _ _ ((B l _ : ℂ) • ξ _)⟫_ℂ
    simp only [smul_apply, inner_smul_right, map_smul, inner_smul_left, Complex.conj_ofReal]
    rw [hkB, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun ξ ↦ ?_
  have h2 (η : PiLp 2 (fun _ : n ↦ E)) : ‖⟪η, T' ξ⟫_ℂ‖ ≤ ‖T‖ * (‖η‖ * ‖ξ‖) := by
    rw [hin]
    calc ‖∑ l, ⟪c η l, T (c ξ l)⟫_ℂ‖ ≤ ∑ l, ‖c η l‖ * (‖T‖ * ‖c ξ l‖) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ (norm_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _)))
      _ = ‖T‖ * ∑ l, ‖c η l‖ * ‖c ξ l‖ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ ↦ by ring
      _ ≤ ‖T‖ * (√(∑ l, ‖c η l‖ ^ 2) * √(∑ l, ‖c ξ l‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) (norm_nonneg _)
      _ = ‖T‖ * (‖η‖ * ‖ξ‖) := by
          rw [hc, hc, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  have h3 := h2 (T' ξ)
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm] at h3
  rcases eq_or_lt_of_le (norm_nonneg (T' ξ)) with h4 | h4
  · rw [← h4]
    positivity
  · refine le_of_mul_le_mul_left ?_ h4
    calc ‖T' ξ‖ * ‖T' ξ‖ = ‖T' ξ‖ ^ 2 := (sq _).symm
      _ ≤ _ := h3
      _ = _ := by ring

end Toolkit.Foundations.Operator
