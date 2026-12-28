module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Papers.LiminaryCharacterization20261113.Helpers.CitedSources

/-!
# Traces of positive operators and nearly orthonormal families

A positive operator of trace at most `c` has diagonal sums at most `R * c` along every finite family
of vectors whose Gram matrix has row sums at most `R`.
-/

@[expose] public section

open Set
open scoped ComplexOrder InnerProductSpace

universe u

namespace Papers.LiminaryCharacterization20261113.Helpers

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Bombieri's inequality**: if [the Gram matrix of a finite family has row sums at most
R](hyp:hR), then [the squares of the inner products of a vector with the family add up to at most R
times its squared norm](goal). -/
theorem sum_norm_inner_sq_le_of_gram {K : Type*} [Fintype K] (η : K → H) {R : ℝ}
    (hR0 : 0 ≤ R) (hR : ∀ k, ∑ l, ‖⟪η k, η l⟫_ℂ‖ ≤ R) (x : H) :
    ∑ k, ‖⟪η k, x⟫_ℂ‖ ^ 2 ≤ R * ‖x‖ ^ 2 := by
  let α : K → ℂ := fun k ↦ ⟪η k, x⟫_ℂ
  let w : H := ∑ k, α k • η k
  let s : ℝ := ∑ k, ‖α k‖ ^ 2
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  have hwx : ⟪w, x⟫_ℂ = (s : ℂ) := by
    simp only [w, s, sum_inner, inner_smul_left]
    push_cast
    exact Finset.sum_congr rfl fun k _ ↦ Complex.conj_mul' _
  have hww : ‖w‖ ^ 2 ≤ R * s := by
    have h1 : ‖w‖ ^ 2 ≤ ∑ k, ∑ l, ‖α k‖ * ‖α l‖ * ‖⟪η k, η l⟫_ℂ‖ := by
      have h2 : ((‖w‖ ^ 2 : ℝ) : ℂ) = ∑ k, ∑ l, starRingEnd ℂ (α k) * (α l * ⟪η k, η l⟫_ℂ) := by
        have h3 : ⟪w, w⟫_ℂ = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
          rw [inner_self_eq_norm_sq_to_K]
          norm_cast
        rw [← h3]
        simp only [w, sum_inner, inner_sum, inner_smul_left, inner_smul_right, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
      calc
        ‖w‖ ^ 2 = ‖((‖w‖ ^ 2 : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
        _ ≤ ∑ k, ∑ l, ‖starRingEnd ℂ (α k) * (α l * ⟪η k, η l⟫_ℂ)‖ := by
          rw [h2]
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ norm_sum_le _ _)
        _ = _ := Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by
          rw [norm_mul, norm_mul, RCLike.norm_conj, mul_assoc]
    have h2 (k l : K) : ‖α k‖ * ‖α l‖ * ‖⟪η k, η l⟫_ℂ‖ ≤
        (‖α k‖ ^ 2 * ‖⟪η k, η l⟫_ℂ‖ + ‖α l‖ ^ 2 * ‖⟪η l, η k⟫_ℂ‖) / 2 := by
      rw [norm_inner_symm (η l) (η k)]
      nlinarith [mul_nonneg (sq_nonneg (‖α k‖ - ‖α l‖)) (norm_nonneg ⟪η k, η l⟫_ℂ)]
    have h3 : ∑ k, ∑ l, ‖α k‖ ^ 2 * ‖⟪η k, η l⟫_ℂ‖ ≤ R * s := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [← Finset.mul_sum, mul_comm R]
      exact mul_le_mul_of_nonneg_left (hR k) (sq_nonneg _)
    calc
      ‖w‖ ^ 2 ≤ _ := h1
      _ ≤ ∑ k, ∑ l, (‖α k‖ ^ 2 * ‖⟪η k, η l⟫_ℂ‖ + ‖α l‖ ^ 2 * ‖⟪η l, η k⟫_ℂ‖) / 2 :=
        Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ h2 k l
      _ = (∑ k, ∑ l, ‖α k‖ ^ 2 * ‖⟪η k, η l⟫_ℂ‖ + ∑ k, ∑ l, ‖α l‖ ^ 2 * ‖⟪η l, η k⟫_ℂ‖) / 2 := by
        simp only [← Finset.sum_div, Finset.sum_add_distrib]
      _ = ∑ k, ∑ l, ‖α k‖ ^ 2 * ‖⟪η k, η l⟫_ℂ‖ := by
        rw [Finset.sum_comm (f := fun k l ↦ ‖α l‖ ^ 2 * ‖⟪η l, η k⟫_ℂ‖)]
        ring
      _ ≤ R * s := h3
  have hsw : s ≤ ‖w‖ * ‖x‖ := by
    have h1 := norm_inner_le_norm (𝕜 := ℂ) w x
    rwa [hwx, Complex.norm_real, Real.norm_of_nonneg hs0] at h1
  change s ≤ R * ‖x‖ ^ 2
  rcases hs0.eq_or_lt with h0 | hpos
  · rw [← h0]
    positivity
  · have h1 : s * s ≤ (R * ‖x‖ ^ 2) * s := by
      calc
        s * s ≤ (‖w‖ * ‖x‖) * (‖w‖ * ‖x‖) := by gcongr
        _ = ‖w‖ ^ 2 * ‖x‖ ^ 2 := by ring
        _ ≤ (R * s) * ‖x‖ ^ 2 := by gcongr
        _ = (R * ‖x‖ ^ 2) * s := by ring
    exact le_of_mul_le_mul_right h1 hpos

/-- If [a positive operator has trace at most c](hyp:hT,hc0,hc) and [the Gram matrix of a finite
family of vectors has row sums at most R](hyp:hR0,hR), then [the diagonal inner products of the
operator along the family add up to at most R times c](goal). -/
theorem sum_inner_le_of_trace_le [CompleteSpace H] {T : H →L[ℂ] H} (hT : 0 ≤ T) {c : ℝ}
    (hc0 : 0 ≤ c) (hc : positiveOperatorTrace T ≤ ENNReal.ofReal c) {K : Type*} [Fintype K]
    (η : K → H) {R : ℝ} (hR0 : 0 ≤ R) (hR : ∀ k, ∑ l, ‖⟪η k, η l⟫_ℂ‖ ≤ R) :
    ∑ k, (⟪η k, T (η k)⟫_ℂ).re ≤ R * c := by
  classical
  have hTpos : T.IsPositive := (ContinuousLinearMap.nonneg_iff_isPositive T).mp hT
  let E : Submodule ℂ H := Submodule.span ℂ (Set.range η)
  have : FiniteDimensional ℂ E := FiniteDimensional.span_of_finite ℂ (Set.finite_range η)
  -- The compression of the operator to the span of the family.
  let S : E →ₗ[ℂ] E := (E.orthogonalProjectionOnto.comp (T.comp E.subtypeL)).toLinearMap
  have hS (x y : E) : ⟪x, S y⟫_ℂ = ⟪(x : H), T y⟫_ℂ :=
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left x (T y)
  have hS' (x y : E) : ⟪S x, y⟫_ℂ = ⟪T x, (y : H)⟫_ℂ :=
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right y (T x)
  have hsymm : S.IsSymmetric := by
    intro x y
    rw [hS, hS']
    exact hTpos.isSymmetric x y
  let b := hsymm.eigenvectorBasis rfl
  let lam := hsymm.eigenvalues rfl
  have hlam (j) : (⟪T (b j), (b j : H)⟫_ℂ).re = lam j := by
    rw [← hS', hsymm.apply_eigenvectorBasis, inner_smul_left, inner_self_eq_norm_sq_to_K,
      b.norm_eq_one, RCLike.conj_ofReal]
    simp [lam]
  have hlam0 (j) : 0 ≤ lam j := by
    rw [← hlam]
    exact hTpos.re_inner_nonneg_left _
  have hsum : ∑ j, lam j ≤ c := by
    have horth : Orthonormal ℂ fun j ↦ (b j : H) :=
      b.orthonormal.comp_linearIsometry E.subtypeₗᵢ
    have h1 : ∑ j, ENNReal.ofReal (⟪T (b j), (b j : H)⟫_ℂ).re ≤ ENNReal.ofReal c := by
      refine le_trans ?_ hc
      exact le_iSup_of_le _ (le_iSup_of_le (fun j ↦ (b j : H)) (le_iSup_of_le horth le_rfl))
    simp only [hlam] at h1
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hlam0 j] at h1
    exact (ENNReal.ofReal_le_ofReal_iff hc0).mp h1
  have hquad (x : E) : (⟪(x : H), T x⟫_ℂ).re = ∑ j, lam j * ‖⟪(b j : H), (x : H)⟫_ℂ‖ ^ 2 := by
    rw [← hS, ← b.sum_inner_mul_inner, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : ⟪b j, S x⟫_ℂ = lam j * ⟪b j, x⟫_ℂ := by
      rw [← hsymm, hsymm.apply_eigenvectorBasis, inner_smul_left, RCLike.conj_ofReal]
      rfl
    have h2 : ⟪x, b j⟫_ℂ * ⟪b j, x⟫_ℂ = ((‖⟪(b j : H), (x : H)⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [← inner_conj_symm x (b j), Complex.conj_mul']
      norm_cast
    rw [h1, mul_left_comm, h2, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hη (k : K) : η k ∈ E := Submodule.subset_span ⟨k, rfl⟩
  calc
    ∑ k, (⟪η k, T (η k)⟫_ℂ).re = ∑ k, ∑ j, lam j * ‖⟪(b j : H), η k⟫_ℂ‖ ^ 2 :=
      Finset.sum_congr rfl fun k _ ↦ hquad ⟨η k, hη k⟩
    _ = ∑ j, lam j * ∑ k, ‖⟪η k, (b j : H)⟫_ℂ‖ ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [norm_inner_symm]
    _ ≤ ∑ j, lam j * R := by
      refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hlam0 j)
      have h1 := sum_norm_inner_sq_le_of_gram η hR0 hR (b j : H)
      have h2 : ‖(b j : H)‖ = 1 := b.norm_eq_one j
      rwa [h2, one_pow, mul_one] at h1
    _ = R * ∑ j, lam j := by rw [← Finset.sum_mul, mul_comm]
    _ ≤ R * c := by gcongr

end Papers.LiminaryCharacterization20261113.Helpers
