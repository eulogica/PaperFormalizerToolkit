module

public import Toolkit.Foundations.Operator.CStarSeminormAction
public import Toolkit.Foundations.Operator.CStarTensorNormCompletion
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The spatial seminorm of two representations

Representations π of A on H and ρ of D on K define an action of the algebraic tensor product A ⊗ D
on the algebraic tensor product H ⊗ K, an inner product space which need not be complete. The norm
of the operators π ⊗ ρ is a C*-seminorm on A ⊗ D, the spatial seminorm of π and ρ, and it is a norm
if π and ρ are faithful. A C*-seminorm p dominates the spatial seminorm as soon as the vector
functionals of π ⊗ ρ are bounded for p. -/

@[expose] public section

namespace Toolkit.Foundations.Operator.Nuclearity

open scoped TensorProduct InnerProductSpace

universe u v w x

variable {A : Type u} {D : Type v} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra D]
  {H : Type w} {K : Type x} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ρ : D →⋆ₙₐ[ℂ] (K →L[ℂ] K))

/-- [The action π ⊗ ρ of A ⊗ D on the algebraic tensor product of the two spaces](goal). -/
noncomputable def tensorAction : A ⊗[ℂ] D →ₗ[ℂ] (H ⊗[ℂ] K →L[ℂ] H ⊗[ℂ] K) :=
  TensorProduct.lift (LinearMap.mk₂ ℂ
    (fun a d ↦ (π a).rTensor K * ContinuousLinearMap.lTensor H (ρ d))
    (fun a b d ↦ by rw [map_add, ContinuousLinearMap.rTensor_add, add_mul])
    (fun c a d ↦ by rw [map_smul, ContinuousLinearMap.rTensor_smul, smul_mul_assoc])
    (fun a d e ↦ by rw [map_add, ContinuousLinearMap.lTensor_add, mul_add])
    (fun c a d ↦ by rw [map_smul, ContinuousLinearMap.lTensor_smul, mul_smul_comm]))

lemma tensorAction_tmul (a : A) (d : D) :
    tensorAction π ρ (a ⊗ₜ d) = (π a).rTensor K * ContinuousLinearMap.lTensor H (ρ d) :=
  rfl

lemma tensorAction_tmul_tmul (a : A) (d : D) (ξ : H) (η : K) :
    tensorAction π ρ (a ⊗ₜ d) (ξ ⊗ₜ η) = π a ξ ⊗ₜ ρ d η :=
  rfl

lemma norm_tensorAction_tmul_le (a : A) (d : D) :
    ‖tensorAction π ρ (a ⊗ₜ d)‖ ≤ ‖a‖ * ‖d‖ := by
  rw [tensorAction_tmul]
  refine (norm_mul_le _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) (norm_nonneg _))
  · exact (ContinuousLinearMap.norm_rTensor_le _ _).trans
      (NonUnitalStarAlgHom.norm_apply_le π a)
  · exact (ContinuousLinearMap.norm_lTensor_le _ _).trans
      (NonUnitalStarAlgHom.norm_apply_le ρ d)

lemma tensorAction_mul (x y : A ⊗[ℂ] D) :
    tensorAction π ρ (x * y) = tensorAction π ρ x * tensorAction π ρ y := by
  refine ContinuousLinearMap.coe_injective (TensorProduct.ext' fun ξ η ↦ ?_)
  change tensorAction π ρ (x * y) (ξ ⊗ₜ η) = tensorAction π ρ x (tensorAction π ρ y (ξ ⊗ₜ η))
  induction x with
  | zero => simp only [zero_mul, map_zero, zero_apply]
  | add x x' h h' => simp only [add_mul, map_add, add_apply, h, h']
  | tmul a d =>
    induction y with
    | zero => simp only [mul_zero, map_zero, zero_apply]
    | add y y' h h' => simp only [mul_add, map_add, add_apply, h, h']
    | tmul b e =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, tensorAction_tmul_tmul, tensorAction_tmul_tmul,
        tensorAction_tmul_tmul, map_mul, map_mul]
      rfl

/-- [The operators π ⊗ ρ](hyp:π,ρ) [respect the involution](goal). -/
lemma inner_tensorAction (x : A ⊗[ℂ] D) (ξ η : H ⊗[ℂ] K) :
    ⟪tensorAction π ρ x ξ, η⟫_ℂ = ⟪ξ, tensorAction π ρ (star x) η⟫_ℂ := by
  induction x with
  | zero => simp only [star_zero, map_zero, zero_apply, inner_zero_left, inner_zero_right]
  | add x x' h h' =>
    simp only [star_add, map_add, add_apply, inner_add_left, inner_add_right, h, h']
  | tmul a d =>
    induction ξ with
    | zero => simp only [map_zero, inner_zero_left]
    | add ξ ξ' h h' => simp only [map_add, inner_add_left, h, h']
    | tmul ξ₁ ξ₂ =>
      induction η with
      | zero => simp only [map_zero, inner_zero_right]
      | add η η' h h' => simp only [map_add, inner_add_right, h, h']
      | tmul η₁ η₂ =>
        rw [TensorProduct.star_tmul, tensorAction_tmul_tmul, tensorAction_tmul_tmul,
          TensorProduct.inner_tmul, TensorProduct.inner_tmul, map_star, map_star,
          ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]

lemma norm_tensorAction_sq (x : A ⊗[ℂ] D) (ξ : H ⊗[ℂ] K) :
    ‖tensorAction π ρ x ξ‖ ^ 2 = (⟪ξ, tensorAction π ρ (star x * x) ξ⟫_ℂ).re := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_tensorAction, tensorAction_mul]
  rfl

lemma norm_tensorAction_mul_self_le (x : A ⊗[ℂ] D) :
    ‖tensorAction π ρ x‖ * ‖tensorAction π ρ x‖ ≤ ‖tensorAction π ρ (star x * x)‖ := by
  have h1 : ‖tensorAction π ρ x‖ ≤ √‖tensorAction π ρ (star x * x)‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun ξ ↦ ?_
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [norm_tensorAction_sq, mul_pow, Real.sq_sqrt (norm_nonneg _)]
    calc (⟪ξ, tensorAction π ρ (star x * x) ξ⟫_ℂ).re
        ≤ ‖⟪ξ, tensorAction π ρ (star x * x) ξ⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖ξ‖ * ‖tensorAction π ρ (star x * x) ξ‖ := norm_inner_le_norm _ _
      _ ≤ ‖ξ‖ * (‖tensorAction π ρ (star x * x)‖ * ‖ξ‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖tensorAction π ρ (star x * x)‖ * ‖ξ‖ ^ 2 := by ring
  calc ‖tensorAction π ρ x‖ * ‖tensorAction π ρ x‖
      ≤ √‖tensorAction π ρ (star x * x)‖ * √‖tensorAction π ρ (star x * x)‖ :=
        mul_le_mul h1 h1 (norm_nonneg _) (Real.sqrt_nonneg _)
    _ = ‖tensorAction π ρ (star x * x)‖ := Real.mul_self_sqrt (norm_nonneg _)

lemma norm_tensorAction_star_le (x : A ⊗[ℂ] D) :
    ‖tensorAction π ρ x‖ ≤ ‖tensorAction π ρ (star x)‖ := by
  by_cases h0 : ‖tensorAction π ρ x‖ = 0
  · rw [h0]
    exact norm_nonneg _
  · have h1 := norm_tensorAction_mul_self_le π ρ x
    rw [tensorAction_mul] at h1
    exact le_of_mul_le_mul_right (h1.trans (norm_mul_le _ _))
      (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))

/-- [The spatial seminorm of two representations π and ρ](goal): the norm of the operators π ⊗ ρ. -/
noncomputable def spatialSeminorm : RingSeminorm (A ⊗[ℂ] D) where
  toFun x := ‖tensorAction π ρ x‖
  map_zero' := by rw [map_zero, norm_zero]
  add_le' x y := by
    rw [map_add]
    exact norm_add_le _ _
  neg' x := by rw [map_neg, norm_neg]
  mul_le' x y := by
    rw [tensorAction_mul]
    exact norm_mul_le _ _

lemma spatialSeminorm_apply (x : A ⊗[ℂ] D) :
    spatialSeminorm π ρ x = ‖tensorAction π ρ x‖ :=
  rfl

/-- [The spatial seminorm of two representations](hyp:π,ρ) [is a C*-seminorm](goal). -/
theorem isCStarSeminorm_spatialSeminorm : IsCStarSeminorm (spatialSeminorm π ρ) := by
  have h1 (x : A ⊗[ℂ] D) : ‖tensorAction π ρ (star x)‖ = ‖tensorAction π ρ x‖ := by
    refine le_antisymm ?_ (norm_tensorAction_star_le π ρ x)
    simpa only [star_star] using norm_tensorAction_star_le π ρ (star x)
  refine ⟨fun c x ↦ ?_, h1, fun x ↦ le_antisymm ?_ (norm_tensorAction_mul_self_le π ρ x)⟩
  · rw [spatialSeminorm_apply, spatialSeminorm_apply, map_smul, norm_smul]
  · rw [spatialSeminorm_apply, spatialSeminorm_apply, tensorAction_mul]
    exact (norm_mul_le _ _).trans_eq (by rw [h1])

/-- [The slice of A ⊗ D at the functional a ↦ ⟨ξ', π(a)ξ⟩](goal), with values in D. -/
noncomputable def vectorSlice (D : Type v) [NonUnitalCStarAlgebra D] (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H))
    (ξ' ξ : H) : A ⊗[ℂ] D →ₗ[ℂ] D :=
  (TensorProduct.lid ℂ D).toLinearMap.comp (LinearMap.rTensor D
    ((innerSL ℂ ξ').toLinearMap.comp ((ContinuousLinearMap.apply ℂ H ξ).toLinearMap.comp
      (π : A →ₗ[ℂ] (H →L[ℂ] H)))))

lemma vectorSlice_tmul (ξ' ξ : H) (a : A) (d : D) :
    vectorSlice D π ξ' ξ (a ⊗ₜ d) = ⟪ξ', π a ξ⟫_ℂ • d :=
  rfl

lemma inner_tensorAction_tmul (ξ ξ' : H) (η η' : K) (z : A ⊗[ℂ] D) :
    ⟪ξ' ⊗ₜ[ℂ] η', tensorAction π ρ z (ξ ⊗ₜ η)⟫_ℂ = ⟪η', ρ (vectorSlice D π ξ' ξ z) η⟫_ℂ := by
  induction z with
  | zero => simp only [map_zero, zero_apply, inner_zero_right]
  | add z z' h h' => simp only [map_add, add_apply, inner_add_right, h, h']
  | tmul a d =>
    rw [tensorAction_tmul_tmul, TensorProduct.inner_tmul, vectorSlice_tmul, map_smul, smul_apply,
      inner_smul_right]

lemma apply_vectorSlice_eq_zero {z : A ⊗[ℂ] D} (hz : tensorAction π ρ z = 0) (ξ' ξ : H) :
    ρ (vectorSlice D π ξ' ξ z) = 0 :=
  ContinuousLinearMap.ext fun η ↦ ext_inner_left ℂ fun η' ↦ by
    rw [← inner_tensorAction_tmul, hz, zero_apply, zero_apply, inner_zero_right, inner_zero_right]

/-- [An element of A ⊗ D all of whose slices at vector functionals vanish](hyp:hz), for [a family of
representations which separates the points of A](hyp:hπ), [is zero](goal). -/
theorem eq_zero_of_vectorSlice {ι : Type*} {H : ι → Type w} [∀ i, NormedAddCommGroup (H i)]
    [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)]
    {π : ∀ i, A →⋆ₙₐ[ℂ] (H i →L[ℂ] H i)} (hπ : ∀ a, (∀ i, π i a = 0) → a = 0) {z : A ⊗[ℂ] D}
    (hz : ∀ i ξ' ξ, vectorSlice D (π i) ξ' ξ z = 0) : z = 0 := by
  classical
  let 𝒟 := Module.Basis.ofVectorSpace ℂ D
  refine (TensorProduct.equivFinsuppOfBasisRight 𝒟).injective (Finsupp.ext fun j ↦ ?_)
  rw [map_zero, Finsupp.zero_apply, TensorProduct.equivFinsuppOfBasisRight_apply]
  refine hπ _ fun i ↦ ContinuousLinearMap.ext fun ξ ↦ ext_inner_left ℂ fun ξ' ↦ ?_
  have h3 (z : A ⊗[ℂ] D) : ⟪ξ', π i (TensorProduct.rid ℂ A ((𝒟.coord j).lTensor A z)) ξ⟫_ℂ =
      𝒟.coord j (vectorSlice D (π i) ξ' ξ z) := by
    induction z with
    | zero => simp only [map_zero, zero_apply, inner_zero_right]
    | add z z' h h' => simp only [map_add, add_apply, inner_add_right, h, h']
    | tmul a d =>
      rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul, smul_apply, inner_smul_right,
        vectorSlice_tmul, map_smul, smul_eq_mul, mul_comm]
  rw [h3, hz, map_zero, zero_apply, inner_zero_right]

/-- [If π and ρ are faithful](hyp:hπ,hρ), then [so is π ⊗ ρ on the algebraic tensor product](goal).
-/
theorem tensorAction_injective (hπ : Function.Injective π) (hρ : Function.Injective ρ) :
    Function.Injective (tensorAction π ρ) := by
  refine (injective_iff_map_eq_zero _).mpr fun z hz ↦ ?_
  refine eq_zero_of_vectorSlice (ι := Unit) (π := fun _ ↦ π)
    (fun a ha ↦ hπ ((ha ()).trans (map_zero π).symm)) fun _ ξ' ξ ↦ ?_
  exact hρ ((apply_vectorSlice_eq_zero π ρ hz ξ' ξ).trans (map_zero ρ).symm)

/-- [The spatial norm of two faithful representations](hyp:hπ,hρ), [as a norm](goal). -/
noncomputable def spatialNorm (hπ : Function.Injective π) (hρ : Function.Injective ρ) :
    RingNorm (A ⊗[ℂ] D) :=
  { spatialSeminorm π ρ with
    eq_zero_of_map_eq_zero' := fun _ hx ↦ tensorAction_injective π ρ hπ hρ
      ((norm_eq_zero.mp hx).trans (map_zero _).symm) }

/-- [Powers detect inequalities](goal): if [x^(2^n) ≤ C y^(2^n) for all n](hyp:h), then x ≤ y. -/
lemma le_of_pow_two_pow_le {x y C : ℝ} (hy : 0 ≤ y) (h : ∀ n : ℕ, x ^ 2 ^ n ≤ C * y ^ 2 ^ n) :
    x ≤ y := by
  by_contra! hxy
  have hx : 0 < x := hy.trans_lt hxy
  obtain hy0 | hy0 := hy.eq_or_lt
  · have h1 := h 1
    rw [← hy0, zero_pow (by positivity), mul_zero] at h1
    exact absurd (pow_pos hx _) (not_lt.mpr h1)
  · have h2 : 1 < x / y := (one_lt_div hy0).mpr hxy
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C h2
    have h3 := h n
    have h4 : (x / y) ^ 2 ^ n ≤ C := by
      rw [div_pow]
      exact (div_le_iff₀ (pow_pos hy0 _)).mpr h3
    exact absurd (hn.trans_le (pow_le_pow_right₀ h2.le n.lt_two_pow_self.le)) (not_lt.mpr h4)

/-- **Domination of the spatial seminorm**: let [p be a C*-seminorm on A ⊗ D](hyp:hp) for which
[every vector functional of π ⊗ ρ is bounded](hyp:h). Then [the spatial seminorm of π and ρ is at
most p](goal). -/
theorem spatialSeminorm_le {p : RingSeminorm (A ⊗[ℂ] D)} (hp : IsCStarSeminorm p)
    (h : ∀ ξ : H ⊗[ℂ] K, ∃ C : ℝ, ∀ z, ‖⟪ξ, tensorAction π ρ z ξ⟫_ℂ‖ ≤ C * p z) (z : A ⊗[ℂ] D) :
    spatialSeminorm π ρ z ≤ p z := by
  refine ContinuousLinearMap.opNorm_le_bound _ (apply_nonneg p z) fun ξ ↦ ?_
  obtain ⟨C, hC⟩ := h ξ
  by_cases hξ : ξ = 0
  · rw [hξ, map_zero, norm_zero, mul_zero]
  have hξ0 : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  -- The iterated squares of z* z.
  let s : ℕ → A ⊗[ℂ] D := fun n ↦ Nat.rec (star z * z) (fun _ y ↦ y * y) n
  have hs (n : ℕ) : star (s n) = s n := by
    induction n with
    | zero => exact (star_mul _ _).trans (by rw [star_star]; rfl)
    | succ n ih =>
      change star (s n * s n) = s n * s n
      rw [star_mul, ih]
  have hps (n : ℕ) : p (s n) = (p z ^ 2) ^ 2 ^ n := by
    induction n with
    | zero => exact (hp.map_star_mul_self z).trans (by rw [pow_zero, pow_one, sq])
    | succ n ih =>
      have h1 : s (n + 1) = star (s n) * s n := by rw [hs]
      rw [h1, hp.map_star_mul_self, ih, ← sq, ← pow_mul, ← pow_succ]
  -- The Cauchy–Schwarz inequality.
  have hcs (n : ℕ) : ((‖tensorAction π ρ z ξ‖ / ‖ξ‖) ^ 2) ^ 2 ^ n * ‖ξ‖ ^ 2 ≤
      ‖⟪ξ, tensorAction π ρ (s n) ξ⟫_ℂ‖ := by
    induction n with
    | zero =>
      rw [pow_zero, pow_one, div_pow, div_mul_cancel₀ _ (pow_pos hξ0 2).ne', norm_tensorAction_sq]
      exact Complex.re_le_norm _
    | succ n ih =>
      have h1 : s (n + 1) = star (s n) * s n := by rw [hs]
      have h2 : ‖tensorAction π ρ (s n) ξ‖ ^ 2 ≤ ‖⟪ξ, tensorAction π ρ (s (n + 1)) ξ⟫_ℂ‖ := by
        rw [h1, norm_tensorAction_sq]
        exact Complex.re_le_norm _
      refine le_trans ?_ h2
      have h3 := ih.trans (norm_inner_le_norm ξ (tensorAction π ρ (s n) ξ))
      have h4 : ((‖tensorAction π ρ z ξ‖ / ‖ξ‖) ^ 2) ^ 2 ^ n * ‖ξ‖ ≤
          ‖tensorAction π ρ (s n) ξ‖ := by
        refine le_of_mul_le_mul_left ?_ hξ0
        calc ‖ξ‖ * (((‖tensorAction π ρ z ξ‖ / ‖ξ‖) ^ 2) ^ 2 ^ n * ‖ξ‖)
            = ((‖tensorAction π ρ z ξ‖ / ‖ξ‖) ^ 2) ^ 2 ^ n * ‖ξ‖ ^ 2 := by ring
          _ ≤ _ := h3
      calc ((‖tensorAction π ρ z ξ‖ / ‖ξ‖) ^ 2) ^ 2 ^ (n + 1) * ‖ξ‖ ^ 2
          = (((‖tensorAction π ρ z ξ‖ / ‖ξ‖) ^ 2) ^ 2 ^ n * ‖ξ‖) ^ 2 := by
            rw [pow_succ 2 n, pow_mul, mul_pow]
        _ ≤ ‖tensorAction π ρ (s n) ξ‖ ^ 2 := pow_le_pow_left₀ (by positivity) h4 2
  have h1 : (‖tensorAction π ρ z ξ‖ / ‖ξ‖) ^ 2 ≤ p z ^ 2 := by
    refine le_of_pow_two_pow_le (C := C / ‖ξ‖ ^ 2) (sq_nonneg _) fun n ↦ ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hξ0 2), ← hps]
    exact (hcs n).trans (hC _)
  have h2 := abs_le_of_sq_le_sq' h1 (apply_nonneg p z) |>.2
  rwa [div_le_iff₀ hξ0] at h2

end Toolkit.Foundations.Operator.Nuclearity
