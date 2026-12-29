module

public import Toolkit.Foundations.Operator.SpatialTensorNorm
public import Toolkit.Foundations.Operator.AmenablePropertyT

/-!
# Regular representations tensored with contractions

Let λ be the left regular representation of a discrete group Γ on ℓ²(Γ), S a finite subset of Γ and
v_s contractions on a Hilbert space K. Then the norm of Σ λ_s ⊗ v_s is at most the norm of Σ λ_s. If
the norm of Σ λ_s is the number of elements of S for each finite set S, then the regular
representation has almost invariant vectors.
-/

@[expose] public section

namespace Toolkit.Foundations.Operator

open Nuclearity
open scoped TensorProduct InnerProductSpace ENNReal

section Values

variable {Γ : Type*} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- [The value at t of an element of ℓ²(Γ) ⊗ K](goal), a vector of K. -/
noncomputable def tensorValue (t : Γ) : lp (fun _ : Γ ↦ ℂ) 2 ⊗[ℂ] K →ₗ[ℂ] K :=
  TensorProduct.lift (LinearMap.mk₂ ℂ (fun f k ↦ f t • k)
    (fun f g k ↦ by rw [lp.coeFn_add, Pi.add_apply, add_smul])
    (fun c f k ↦ by rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_smul])
    (fun f k l ↦ smul_add _ _ _)
    (fun c f k ↦ smul_comm _ _ _))

lemma tensorValue_tmul (t : Γ) (f : lp (fun _ : Γ ↦ ℂ) 2) (k : K) :
    tensorValue t (f ⊗ₜ[ℂ] k) = f t • k := rfl

/-- **Parseval's identity for vector-valued functions**: [the inner product of ℓ²(Γ) ⊗ K is the sum
of the inner products of the values](goal). -/
lemma hasSum_inner_tensorValue (F G : lp (fun _ : Γ ↦ ℂ) 2 ⊗[ℂ] K) :
    HasSum (fun t ↦ ⟪tensorValue t F, tensorValue t G⟫_ℂ) ⟪F, G⟫_ℂ := by
  induction F with
  | zero => simpa only [map_zero, inner_zero_left] using hasSum_zero
  | add F F' h h' => simpa only [map_add, inner_add_left] using h.add h'
  | tmul f k =>
    induction G with
    | zero => simpa only [map_zero, inner_zero_right] using hasSum_zero
    | add G G' h h' => simpa only [map_add, inner_add_right] using h.add h'
    | tmul g l =>
      rw [TensorProduct.inner_tmul]
      refine ((lp.hasSum_inner f g).mul_right ⟪k, l⟫_ℂ).congr_fun fun t ↦ ?_
      rw [tensorValue_tmul, tensorValue_tmul, inner_smul_left, inner_smul_right, ← mul_assoc]
      congr 1
      exact mul_comm _ _

/-- [The inner product of a vector with itself is the square of its norm](goal). -/
lemma inner_self_eq_ofReal_norm_sq (x : K) : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]
  exact (Complex.ofReal_pow _ _).symm

/-- [The squared norm is the sum of the squared norms of the values](goal). -/
lemma hasSum_norm_tensorValue (F : lp (fun _ : Γ ↦ ℂ) 2 ⊗[ℂ] K) :
    HasSum (fun t ↦ ‖tensorValue t F‖ ^ 2) (‖F‖ ^ 2) := by
  refine Complex.hasSum_ofReal.mp ?_
  have h2 := hasSum_inner_tensorValue F F
  rw [inner_self_eq_ofReal_norm_sq] at h2
  exact h2.congr_fun fun t ↦ (inner_self_eq_ofReal_norm_sq _).symm

/-- [The norms of the values of an element of ℓ²(Γ) ⊗ K, as an element of ℓ²(Γ)](goal). -/
noncomputable def tensorValueNorm (F : lp (fun _ : Γ ↦ ℂ) 2 ⊗[ℂ] K) : lp (fun _ : Γ ↦ ℂ) 2 :=
  ⟨fun t ↦ (‖tensorValue t F‖ : ℂ), memℓp_gen (by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Complex.norm_real, norm_norm] using
      (hasSum_norm_tensorValue F).summable)⟩

lemma tensorValueNorm_apply (F : lp (fun _ : Γ ↦ ℂ) 2 ⊗[ℂ] K) (t : Γ) :
    tensorValueNorm F t = (‖tensorValue t F‖ : ℂ) := rfl

/-- [Passing to the norms of the values preserves the norm](goal). -/
lemma norm_tensorValueNorm (F : lp (fun _ : Γ ↦ ℂ) 2 ⊗[ℂ] K) : ‖tensorValueNorm F‖ = ‖F‖ := by
  have h1 := lp.hasSum_norm (p := 2) (by norm_num) (tensorValueNorm F)
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, tensorValueNorm_apply, Complex.norm_real,
    norm_norm] at h1
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
    (h1.unique (hasSum_norm_tensorValue F))

end Values

section Group

variable {Γ : Type*} [Group Γ] {A D : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra D]
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- **Absorption by the regular representation**: let [π(a_s) be the operator of s in the regular
representation of Γ](hyp:ha) and [ρ(d_s) contractions](hyp:hd). Then [the spatial norm of Σ a_s ⊗
d_s is at most the norm of the sum of the operators of the elements of S in the regular
representation](goal). -/
theorem spatialSeminorm_sum_regular_le (π : A →⋆ₙₐ[ℂ]
      (lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2)) (ρ : D →⋆ₙₐ[ℂ] (K →L[ℂ] K))
    (S : Finset Γ) {a : Γ → A} {d : Γ → D}
    (ha : ∀ s ∈ S, ∀ f, π (a s) f = lTwoRegular Γ s f) (hd : ∀ s ∈ S, ‖ρ (d s)‖ ≤ 1) :
    spatialSeminorm π ρ (∑ s ∈ S, a s ⊗ₜ[ℂ] d s) ≤
      ‖∑ s ∈ S, ((lTwoRegular Γ s).toContinuousLinearEquiv :
        lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2)‖ := by
  let T := ∑ s ∈ S, ((lTwoRegular Γ s).toContinuousLinearEquiv :
    lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2)
  rw [spatialSeminorm_apply]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun F ↦ ?_
  let F' := tensorAction π ρ (∑ s ∈ S, a s ⊗ₜ[ℂ] d s) F
  -- The values of the image.
  have h1 (s : Γ) (hs : s ∈ S) (t : Γ) :
      tensorValue t (tensorAction π ρ (a s ⊗ₜ[ℂ] d s) F) = ρ (d s) (tensorValue (s⁻¹ * t) F) := by
    induction F with
    | zero => simp only [map_zero]
    | add F G h h' => simp only [map_add, h, h']
    | tmul f k =>
      rw [tensorAction_tmul_tmul, tensorValue_tmul, tensorValue_tmul, map_smul, ha s hs,
        lTwoRegular_apply]
  have hT (t : Γ) : T (tensorValueNorm F) t =
      ((∑ s ∈ S, ‖tensorValue (s⁻¹ * t) F‖ : ℝ) : ℂ) := by
    rw [sum_apply, lp.coeFn_sum, Finset.sum_apply, Complex.ofReal_sum]
    rfl
  have h2 (t : Γ) : ‖tensorValue t F'‖ ^ 2 ≤ ‖T (tensorValueNorm F) t‖ ^ 2 := by
    have h3 : 0 ≤ ∑ s ∈ S, ‖tensorValue (s⁻¹ * t) F‖ := Finset.sum_nonneg fun s _ ↦ norm_nonneg _
    rw [hT, Complex.norm_real, Real.norm_of_nonneg h3]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    have h4 : tensorValue t F' = ∑ s ∈ S, ρ (d s) (tensorValue (s⁻¹ * t) F) := by
      change tensorValue t (tensorAction π ρ (∑ s ∈ S, a s ⊗ₜ[ℂ] d s) F) = _
      rw [map_sum, sum_apply, map_sum]
      exact Finset.sum_congr rfl fun s hs ↦ h1 s hs t
    rw [h4]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s hs ↦ ?_)
    exact ((ρ (d s)).le_opNorm _).trans ((mul_le_mul_of_nonneg_right (hd s hs)
      (norm_nonneg _)).trans_eq (one_mul _))
  have h3 := lp.hasSum_norm (p := 2) (by norm_num) (T (tensorValueNorm F))
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat] at h3
  have h4 : ‖F'‖ ^ 2 ≤ ‖T (tensorValueNorm F)‖ ^ 2 := hasSum_le h2 (hasSum_norm_tensorValue F') h3
  calc ‖F'‖ ≤ ‖T (tensorValueNorm F)‖ :=
        (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h4
    _ ≤ ‖T‖ * ‖tensorValueNorm F‖ := T.le_opNorm _
    _ = ‖T‖ * ‖F‖ := by rw [norm_tensorValueNorm]

/-- **Almost invariant vectors from norms**: let [the sum of the operators of the elements of a
finite set S containing 1 have norm at least the number of elements of S](hyp:h1,hS). Then [for each
ε > 0 some unit vector of ℓ²(Γ) is moved by less than ε by each element of S](goal). -/
theorem exists_almost_invariant_of_card_le_norm (S : Finset Γ) (h1 : 1 ∈ S)
    (hS : (S.card : ℝ) ≤ ‖∑ s ∈ S, ((lTwoRegular Γ s).toContinuousLinearEquiv :
      lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2)‖) {ε : ℝ} (hε : 0 < ε) :
    ∃ ξ : lp (fun _ : Γ ↦ ℂ) 2, ‖ξ‖ = 1 ∧ ∀ s ∈ S, ‖lTwoRegular Γ s ξ - ξ‖ < ε := by
  classical
  let T := ∑ s ∈ S, ((lTwoRegular Γ s).toContinuousLinearEquiv :
    lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2)
  obtain ⟨η, hη0, hη1, hη2⟩ : ∃ η : ℝ, 0 < η ∧ η < 1 ∧ 4 * η < ε ^ 2 := by
    refine ⟨min (1 / 2) (ε ^ 2 / 8), by positivity, (min_le_left _ _).trans_lt (by norm_num), ?_⟩
    have := min_le_right (1 / 2 : ℝ) (ε ^ 2 / 8)
    nlinarith [sq_pos_of_pos hε]
  have hc : (1 : ℝ) ≤ S.card := by exact_mod_cast Finset.card_pos.mpr ⟨1, h1⟩
  obtain ⟨x, hx⟩ : ∃ x, (S.card - η) * ‖x‖ < ‖T x‖ :=
    T.exists_mul_lt_of_lt_opNorm (by linarith) (by linarith)
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [norm_zero, mul_zero, map_zero, norm_zero] at hx
    exact lt_irrefl _ hx
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  let ξ : lp (fun _ : Γ ↦ ℂ) 2 := ((‖x‖⁻¹ : ℝ) : ℂ) • x
  have hξ : ‖ξ‖ = 1 := by
    rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hxn.ne']
  have hTξ : S.card - η < ‖T ξ‖ := by
    rw [map_smul, norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_eq_div,
      lt_div_iff₀ hxn]
    exact hx
  have hT (y) : T y = ∑ s ∈ S, lTwoRegular Γ s y := sum_apply _ _ _
  refine ⟨ξ, hξ, fun s hs ↦ ?_⟩
  by_cases hs1 : s = 1
  · rw [hs1, map_one]
    simpa using hε
  · -- The sum of the two vectors is almost 2.
    have h2 : 2 - η < ‖lTwoRegular Γ s ξ + ξ‖ := by
      have h3 : T ξ = (lTwoRegular Γ s ξ + ξ) + ∑ t ∈ (S.erase 1).erase s, lTwoRegular Γ t ξ := by
        rw [hT, ← Finset.add_sum_erase S _ h1,
          ← Finset.add_sum_erase (S.erase 1) _ (Finset.mem_erase.mpr ⟨hs1, hs⟩), ← add_assoc]
        congr 1
        rw [map_one, add_comm]
        rfl
      have h4 : ‖∑ t ∈ (S.erase 1).erase s, lTwoRegular Γ t ξ‖ ≤ S.card - 2 := by
        refine (norm_sum_le _ _).trans ?_
        simp only [LinearIsometryEquiv.norm_map, hξ, Finset.sum_const, nsmul_eq_mul, mul_one]
        have h5 := Finset.card_erase_add_one h1
        have h6 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hs1, hs⟩)
        have h7 : (((S.erase 1).erase s).card : ℝ) + 1 + 1 = S.card := by exact_mod_cast (by omega)
        linarith
      have h5 := norm_add_le (lTwoRegular Γ s ξ + ξ) (∑ t ∈ (S.erase 1).erase s, lTwoRegular Γ t ξ)
      rw [← h3] at h5
      linarith
    have h3 := parallelogram_law_with_norm ℂ (lTwoRegular Γ s ξ) ξ
    rw [LinearIsometryEquiv.norm_map, hξ] at h3
    refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
    nlinarith [norm_nonneg (lTwoRegular Γ s ξ + ξ)]

end Group

end Toolkit.Foundations.Operator
