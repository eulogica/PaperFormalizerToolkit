module

public import Toolkit.Staging.CStarTensorNorms.LeastNorm
public import Mathlib.Analysis.CStarAlgebra.ApproximateUnit

/-!
# Multiplication with the commutant

Let π be a representation of a C*-algebra A, and let D be the commutant of π(A). The products π(a) d
define a *-homomorphism from A ⊗ D into the bounded operators. If the C*-norm on A ⊗ D is unique,
then this *-homomorphism is dominated by the operators λ ⊗ id, for each faithful representation λ
of A. So it respects positivity of the numerical range. -/

@[expose] public section

namespace Toolkit.Foundations.Operator.Nuclearity

open Toolkit.Tricks.Analysis.Normed Filter Topology
open scoped TensorProduct InnerProductSpace

universe u v w

variable {A : Type u} [NonUnitalCStarAlgebra A] {H : Type u} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

/-- [The commutant of the image of a representation](goal). -/
noncomputable abbrev commutantAlgebra (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) : StarSubalgebra ℂ (H →L[ℂ] H) :=
  StarSubalgebra.centralizer ℂ (Set.range π)

instance isClosed_commutantAlgebra (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) :
    IsClosed (commutantAlgebra π : Set (H →L[ℂ] H)) := by
  rw [StarSubalgebra.coe_centralizer]
  exact Set.isClosed_centralizer _

lemma mem_commutantAlgebra {π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)} {y : H →L[ℂ] H}
    (hy : ∀ a, y * π a = π a * y) : y ∈ commutantAlgebra π := by
  rw [StarSubalgebra.mem_centralizer_iff]
  rintro _ ⟨a, rfl⟩
  refine ⟨(hy a).symm, ?_⟩
  rw [← map_star]
  exact (hy (star a)).symm

lemma commutantAlgebra_comm {π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)} (d : commutantAlgebra π) (a : A) :
    π a * (d : H →L[ℂ] H) = d * π a :=
  ((StarSubalgebra.mem_centralizer_iff ℂ).mp d.2 _ ⟨a, rfl⟩).1

variable (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H))

/-- [The inclusion of the commutant in the bounded operators](goal). -/
noncomputable def commutantInclusion : commutantAlgebra π →⋆ₙₐ[ℂ] (H →L[ℂ] H) :=
  ((commutantAlgebra π).subtype : commutantAlgebra π →⋆ₙₐ[ℂ] (H →L[ℂ] H))

lemma commutantInclusion_apply (d : commutantAlgebra π) : commutantInclusion π d = d := rfl

/-- [The linear map a ⊗ d ↦ π(a) d](goal) on the tensor product of A and the commutant. -/
noncomputable def commutantMul : A ⊗[ℂ] commutantAlgebra π →ₗ[ℂ] (H →L[ℂ] H) :=
  TensorProduct.lift ((LinearMap.mul ℂ (H →L[ℂ] H)).compl₁₂ (π : A →ₗ[ℂ] (H →L[ℂ] H))
    (commutantInclusion π : commutantAlgebra π →ₗ[ℂ] (H →L[ℂ] H)))

lemma commutantMul_tmul (a : A) (d : commutantAlgebra π) :
    commutantMul π (a ⊗ₜ d) = π a * (d : H →L[ℂ] H) := rfl

lemma commutantMul_mul (x y : A ⊗[ℂ] commutantAlgebra π) :
    commutantMul π (x * y) = commutantMul π x * commutantMul π y := by
  induction x with
  | zero => simp only [zero_mul, map_zero]
  | add x x' h h' => simp only [add_mul, map_add, h, h']
  | tmul a d =>
    induction y with
    | zero => simp only [mul_zero, map_zero]
    | add y y' h h' => simp only [mul_add, map_add, h, h']
    | tmul b e =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, commutantMul_tmul, commutantMul_tmul,
        commutantMul_tmul, map_mul, mul_assoc, mul_assoc]
      congr 1
      rw [← mul_assoc, ← commutantAlgebra_comm d b, mul_assoc]
      rfl

lemma commutantMul_star (x : A ⊗[ℂ] commutantAlgebra π) :
    commutantMul π (star x) = star (commutantMul π x) := by
  induction x with
  | zero => simp only [star_zero, map_zero]
  | add x x' h h' => simp only [star_add, map_add, h, h']
  | tmul a d =>
    rw [TensorProduct.star_tmul, commutantMul_tmul, commutantMul_tmul, star_mul,
      commutantAlgebra_comm, map_star]
    rfl

variable {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- [The maximum of the spatial norm for a faithful representation λ and the norm of the products
with the commutant](goal), as a norm. -/
noncomputable def commutantNorm {l : A →⋆ₙₐ[ℂ] (K →L[ℂ] K)} (hl : Function.Injective l) :
    RingNorm (A ⊗[ℂ] commutantAlgebra π) where
  toFun x := max ‖tensorAction l (commutantInclusion π) x‖ ‖commutantMul π x‖
  map_zero' := by rw [map_zero, map_zero, norm_zero, norm_zero, max_self]
  add_le' x y := by
    rw [map_add, map_add]
    exact max_le ((norm_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
      ((norm_add_le _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))
  neg' x := by rw [map_neg, map_neg, norm_neg, norm_neg]
  mul_le' x y := by
    rw [tensorAction_mul, commutantMul_mul]
    exact max_le ((norm_mul_le _ _).trans (mul_le_mul (le_max_left _ _) (le_max_left _ _)
        (norm_nonneg _) ((norm_nonneg _).trans (le_max_left _ _))))
      ((norm_mul_le _ _).trans (mul_le_mul (le_max_right _ _) (le_max_right _ _)
        (norm_nonneg _) ((norm_nonneg _).trans (le_max_left _ _))))
  eq_zero_of_map_eq_zero' x hx := by
    have h1 : ‖tensorAction l (commutantInclusion π) x‖ ≤ 0 := (le_max_left _ _).trans_eq hx
    exact tensorAction_injective l (commutantInclusion π) hl Subtype.val_injective
      ((norm_le_zero_iff.mp h1).trans (map_zero _).symm)

lemma isCStarTensorNorm_commutantNorm {l : A →⋆ₙₐ[ℂ] (K →L[ℂ] K)} (hl : Function.Injective l) :
    IsCStarTensorNorm (commutantNorm π hl) := by
  have h1 := isCStarSeminorm_spatialSeminorm l (commutantInclusion π)
  refine ⟨fun c x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · change max ‖tensorAction l (commutantInclusion π) (c • x)‖ ‖commutantMul π (c • x)‖ =
      ‖c‖ * max ‖tensorAction l (commutantInclusion π) x‖ ‖commutantMul π x‖
    rw [map_smul, map_smul, norm_smul, norm_smul, mul_max_of_nonneg _ _ (norm_nonneg c)]
  · change max ‖tensorAction l (commutantInclusion π) (star x)‖ ‖commutantMul π (star x)‖ =
      max ‖tensorAction l (commutantInclusion π) x‖ ‖commutantMul π x‖
    rw [commutantMul_star, norm_star]
    exact congrArg (max · _) (h1.map_star x)
  · change max ‖tensorAction l (commutantInclusion π) (star x * x)‖ ‖commutantMul π (star x * x)‖ =
      max ‖tensorAction l (commutantInclusion π) x‖ ‖commutantMul π x‖ *
        max ‖tensorAction l (commutantInclusion π) x‖ ‖commutantMul π x‖
    have h2 : ‖tensorAction l (commutantInclusion π) (star x * x)‖ =
        ‖tensorAction l (commutantInclusion π) x‖ * ‖tensorAction l (commutantInclusion π) x‖ :=
      h1.map_star_mul_self x
    rw [h2, commutantMul_mul, commutantMul_star, CStarRing.norm_star_mul_self]
    have h3 := norm_nonneg (tensorAction l (commutantInclusion π) x)
    have h4 := norm_nonneg (commutantMul π x)
    rcases le_total ‖tensorAction l (commutantInclusion π) x‖ ‖commutantMul π x‖ with h | h
    · rw [max_eq_right h, max_eq_right (mul_self_le_mul_self h3 h)]
    · rw [max_eq_left h, max_eq_left (mul_self_le_mul_self h4 h)]

/-- [If the C*-norm on the tensor products with A is unique](hyp:hA), then [the products with the
commutant are dominated by the spatial norm](goal). -/
theorem norm_commutantMul_le (hA : HasUniqueCStarTensorNorm.{u, u} A) {l : A →⋆ₙₐ[ℂ] (K →L[ℂ] K)}
    (hl : Function.Injective l) (x : A ⊗[ℂ] commutantAlgebra π) :
    ‖commutantMul π x‖ ≤ ‖tensorAction l (commutantInclusion π) x‖ := by
  have h1 := isCStarSeminorm_spatialSeminorm l (commutantInclusion π)
  have h2 : IsCStarTensorNorm (spatialNorm l (commutantInclusion π) hl Subtype.val_injective) :=
    ⟨h1.map_smul, h1.map_star, h1.map_star_mul_self⟩
  have h3 := (hA (commutantAlgebra π)).unique (isCStarTensorNorm_commutantNorm π hl) h2
  exact (le_max_right _ _).trans_eq
    (congrArg (fun p : RingNorm (A ⊗[ℂ] commutantAlgebra π) ↦ p x) h3)

/-- [For an approximate unit e of A and a vector v in the closure of π(A)H](hyp:hd), [the vectors
π(e)v tend to v](goal). -/
lemma tendsto_approximateUnit_apply {l : Filter A} {ξ : H}
    (hl : ∀ a, Tendsto (fun e ↦ e * a) l (𝓝 a)) (hl1 : ∀ᶠ e in l, ‖e‖ ≤ 1)
    (hd : DenseRange fun a ↦ π a ξ) (v : H) :
    Tendsto (fun e ↦ π e v) l (𝓝 v) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨a, ha⟩ := hd.exists_dist_lt v (show 0 < ε / 3 by positivity)
  have h1 : Tendsto (fun e ↦ π (e * a) ξ) l (𝓝 (π a ξ)) := by
    have h2 : Continuous fun a ↦ π a ξ :=
      (AddMonoidHomClass.continuous_of_bound π 1 fun a ↦
        (NonUnitalStarAlgHom.norm_apply_le π a).trans_eq (one_mul _).symm).clm_apply
          continuous_const
    exact (h2.tendsto a).comp (hl a)
  filter_upwards [hl1, Metric.tendsto_nhds.mp h1 (ε / 3) (by positivity)] with e he he'
  have h3 : ‖π e v - π (e * a) ξ‖ ≤ ‖v - π a ξ‖ := by
    rw [map_mul, mul_apply_eq_comp, ← map_sub]
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
    exact (NonUnitalStarAlgHom.norm_apply_le π e).trans he
  rw [dist_eq_norm] at ha he' ⊢
  have h4 : π e v - v = (π e v - π (e * a) ξ) + ((π (e * a) ξ - π a ξ) - (v - π a ξ)) := by abel
  rw [h4]
  refine (norm_add_le _ _).trans_lt ((add_le_add_right (norm_sub_le _ _) _).trans_lt ?_)
  linarith

/-- **Transfer of positivity**: assume that [the C*-norm on the tensor products with A is
unique](hyp:hA), and let [ξ be a cyclic vector of π](hyp:hd) and [λ a faithful
representation](hyp:hl). If [the operator (λ ⊗ id)(z) has a nonnegative real part](hyp:hz), then [so
has the operator commutantMul z, at the vector ξ](goal). -/
theorem re_inner_commutantMul_nonneg (hA : HasUniqueCStarTensorNorm.{u, u} A)
    {l : A →⋆ₙₐ[ℂ] (K →L[ℂ] K)} (hl : Function.Injective l) {ξ : H}
    (hd : DenseRange fun a ↦ π a ξ) {z : A ⊗[ℂ] commutantAlgebra π}
    (hz : ∀ W, 0 ≤ (⟪W, tensorAction l (commutantInclusion π) z W⟫_ℂ).re) :
    0 ≤ (⟪ξ, commutantMul π z ξ⟫_ℂ).re := by
  let _ := CStarAlgebra.spectralOrder A
  let _ := CStarAlgebra.spectralOrderedRing A
  let σ := tensorAction l (commutantInclusion π)
  let N : ℝ := ‖σ z‖
  -- The estimate for the operators 1 - s σ(z).
  have h1 {s : ℝ} (hs : 0 < s) (W : K ⊗[ℂ] H) :
      ‖W - (s : ℂ) • σ z W‖ ^ 2 ≤ (1 + s ^ 2 * N ^ 2) * ‖W‖ ^ 2 := by
    rw [norm_sub_sq (𝕜 := ℂ), inner_smul_right, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg hs.le]
    have h2 : 0 ≤ RCLike.re ((s : ℂ) * ⟪W, σ z W⟫_ℂ) := by
      change 0 ≤ ((s : ℂ) * ⟪W, σ z W⟫_ℂ).re
      rw [Complex.re_ofReal_mul]
      exact mul_nonneg hs.le (hz W)
    have h3 : (s * ‖σ z W‖) ^ 2 ≤ (s * (N * ‖W‖)) ^ 2 := by
      have := (σ z).le_opNorm W
      gcongr
    linarith [h3, h2, mul_pow s (N * ‖W‖) 2, mul_pow N ‖W‖ 2]
  -- The estimate for elements near 1 - s z.
  have h2 {s : ℝ} (hs : 0 < s) {e : A} (he : ‖e‖ ≤ 1) :
      ‖π e ξ - (s : ℂ) • commutantMul π z (π e ξ)‖ ≤ √(1 + s ^ 2 * N ^ 2) * ‖ξ‖ := by
    let E : A ⊗[ℂ] commutantAlgebra π := e ⊗ₜ 1
    have h3 : ‖σ (E - (s : ℂ) • (z * E))‖ ≤ √(1 + s ^ 2 * N ^ 2) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun W ↦ ?_
      have h4 : ‖σ E‖ ≤ 1 := by
        refine ((isCStarSeminorm_spatialSeminorm l (commutantInclusion π)).tmul_le e 1).trans ?_
        exact mul_le_one₀ he (norm_nonneg _) (ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := H))
      have h5 : ‖σ E W‖ ≤ ‖W‖ :=
        ((σ E).le_opNorm W).trans (mul_le_of_le_one_left (norm_nonneg _) h4)
      have h6 : σ (E - (s : ℂ) • (z * E)) W = σ E W - (s : ℂ) • σ z (σ E W) := by
        have h7 : σ (z * E) = σ z * σ E := tensorAction_mul _ _ z E
        rw [map_sub, map_smul, h7]
        rfl
      rw [h6]
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      exact (h1 hs _).trans (by gcongr)
    have h8 := (norm_commutantMul_le π hA hl (E - (s : ℂ) • (z * E))).trans h3
    have h9 : commutantMul π (E - (s : ℂ) • (z * E)) ξ =
        π e ξ - (s : ℂ) • commutantMul π z (π e ξ) := by
      have h7 : commutantMul π E = π e := by
        change π e * ((1 : commutantAlgebra π) : H →L[ℂ] H) = π e
        rw [OneMemClass.coe_one, mul_one]
      rw [map_sub, map_smul, commutantMul_mul, h7]
      rfl
    rw [← h9]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right h8 (norm_nonneg ξ))
  -- The limit along an approximate unit.
  have hu := CStarAlgebra.increasingApproximateUnit A
  have h3 {s : ℝ} (hs : 0 < s) :
      ‖ξ - (s : ℂ) • commutantMul π z ξ‖ ≤ √(1 + s ^ 2 * N ^ 2) * ‖ξ‖ := by
    have h4 := tendsto_approximateUnit_apply π hu.tendsto_mul_right hu.eventually_norm hd ξ
    have h5 : Continuous fun v ↦ ‖v - (s : ℂ) • commutantMul π z v‖ := by fun_prop
    have := hu.neBot
    exact le_of_tendsto ((h5.tendsto ξ).comp h4) (hu.eventually_norm.mono fun e he ↦ h2 hs he)
  -- The derivative at 0.
  by_contra! hneg
  let r : ℝ := -(⟪ξ, commutantMul π z ξ⟫_ℂ).re
  have hr : 0 < r := neg_pos.mpr hneg
  let M : ℝ := N ^ 2 * ‖ξ‖ ^ 2
  have hM : 0 ≤ M := by positivity
  let s : ℝ := r / (M + 1)
  have hs : 0 < s := by positivity
  have h4 := pow_le_pow_left₀ (norm_nonneg _) (h3 hs) 2
  rw [mul_pow, Real.sq_sqrt (by positivity), norm_sub_sq (𝕜 := ℂ), inner_smul_right] at h4
  have h5 : RCLike.re ((s : ℂ) * ⟪ξ, commutantMul π z ξ⟫_ℂ) = -(s * r) := by
    change ((s : ℂ) * ⟪ξ, commutantMul π z ξ⟫_ℂ).re = _
    rw [Complex.re_ofReal_mul]
    simp only [r]
    ring
  rw [h5] at h4
  have h6 : 2 * (s * r) ≤ s * (s * M) := by
    have h7 := sq_nonneg ‖(s : ℂ) • commutantMul π z ξ‖
    have h8 : (1 + s ^ 2 * N ^ 2) * ‖ξ‖ ^ 2 = ‖ξ‖ ^ 2 + s * (s * M) := by simp only [M]; ring
    rw [h8] at h4
    linarith
  have h7 : 2 * r ≤ s * M := by
    refine le_of_mul_le_mul_left ?_ hs
    linarith
  have h8 : s * M ≤ r := by
    change r / (M + 1) * M ≤ r
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  linarith

end Toolkit.Foundations.Operator.Nuclearity
