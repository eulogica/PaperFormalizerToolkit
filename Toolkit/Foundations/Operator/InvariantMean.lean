module

public import Toolkit.Foundations.Operator.AmenablePropertyT
public import Mathlib.Analysis.Normed.Module.WeakDual

/-!
# Invariant means from almost invariant vectors

If the regular representation of a discrete group Γ on ℓ²(Γ) has almost invariant unit vectors, then
Γ has an invariant mean. The mean is a weak-star limit of the functionals f ↦ Σ f(t)|ξ(t)|² for
almost invariant unit vectors ξ. The converse is Day's theorem. -/

@[expose] public section

namespace Toolkit.Foundations.Operator

open Filter
open scoped ENNReal

variable {Γ : Type*}

/-- [The squares of the absolute values of a vector of ℓ²(Γ) have the square of the norm as their
sum](goal). -/
lemma hasSum_norm_sq (ξ : lp (fun _ : Γ ↦ ℂ) 2) : HasSum (fun t ↦ ‖ξ t‖ ^ 2) (‖ξ‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using lp.hasSum_norm (p := 2) (by norm_num) ξ

lemma norm_mul_sq_le (f : lp (fun _ : Γ ↦ ℝ) ∞) (ξ : lp (fun _ : Γ ↦ ℂ) 2) (t : Γ) :
    ‖f t * ‖ξ t‖ ^ 2‖ ≤ ‖f‖ * ‖ξ t‖ ^ 2 := by
  rw [norm_mul, norm_pow, norm_norm]
  exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm ENNReal.top_ne_zero f t) (sq_nonneg _)

/-- [The products of a bounded function and |ξ|² are summable](goal). -/
lemma summable_mul_sq (f : lp (fun _ : Γ ↦ ℝ) ∞) (ξ : lp (fun _ : Γ ↦ ℂ) 2) :
    Summable fun t ↦ f t * ‖ξ t‖ ^ 2 :=
  Summable.of_norm_bounded ((hasSum_norm_sq ξ).summable.mul_left ‖f‖) (norm_mul_sq_le f ξ)

/-- [The mean of bounded functions with respect to the density |ξ|²](goal) of [a vector of
ℓ²(Γ)](hyp:ξ). -/
noncomputable def vectorMean (ξ : lp (fun _ : Γ ↦ ℂ) 2) : lp (fun _ : Γ ↦ ℝ) ∞ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∑' t, f t * ‖ξ t‖ ^ 2
      map_add' := fun f g ↦ by
        simp only [lp.coeFn_add, Pi.add_apply, add_mul]
        exact (summable_mul_sq f ξ).tsum_add (summable_mul_sq g ξ)
      map_smul' := fun c f ↦ by
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, RingHom.id_apply]
        exact tsum_mul_left }
    (‖ξ‖ ^ 2) fun f ↦ by
      rw [mul_comm]
      exact tsum_of_norm_bounded ((hasSum_norm_sq ξ).mul_left ‖f‖) (norm_mul_sq_le f ξ)

lemma vectorMean_apply (ξ : lp (fun _ : Γ ↦ ℂ) 2) (f : lp (fun _ : Γ ↦ ℝ) ∞) :
    vectorMean ξ f = ∑' t, f t * ‖ξ t‖ ^ 2 := rfl

lemma norm_vectorMean_le (ξ : lp (fun _ : Γ ↦ ℂ) 2) : ‖vectorMean ξ‖ ≤ ‖ξ‖ ^ 2 :=
  LinearMap.mkContinuous_norm_le _ (sq_nonneg _) _

lemma vectorMean_one (ξ : lp (fun _ : Γ ↦ ℂ) 2) : vectorMean ξ 1 = ‖ξ‖ ^ 2 := by
  rw [vectorMean_apply]
  simp only [lp.infty_coeFn_one, Pi.one_apply, one_mul]
  exact (hasSum_norm_sq ξ).tsum_eq

lemma vectorMean_nonneg (ξ : lp (fun _ : Γ ↦ ℂ) 2) {f : lp (fun _ : Γ ↦ ℝ) ∞} (hf : ∀ t, 0 ≤ f t) :
    0 ≤ vectorMean ξ f :=
  tsum_nonneg fun t ↦ mul_nonneg (hf t) (sq_nonneg _)

/-- [The means of two unit vectors](hyp:hξ,hη) [at distance less than ε](hyp:h) [differ on f by at
most 3ε‖f‖](goal). -/
lemma abs_vectorMean_sub_le {ξ η : lp (fun _ : Γ ↦ ℂ) 2} (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1) {ε : ℝ}
    (hε : 0 < ε) (h : ‖ξ - η‖ < ε) (f : lp (fun _ : Γ ↦ ℝ) ∞) :
    |vectorMean ξ f - vectorMean η f| ≤ ‖f‖ * (3 * ε) := by
  have h1 : HasSum (fun t ↦ ‖f‖ * (‖(ξ - η) t‖ ^ 2 / (2 * ε) + ε * (‖ξ t‖ ^ 2 + ‖η t‖ ^ 2)))
      (‖f‖ * (‖ξ - η‖ ^ 2 / (2 * ε) + ε * (‖ξ‖ ^ 2 + ‖η‖ ^ 2))) :=
    (((hasSum_norm_sq (ξ - η)).div_const _).add
      (((hasSum_norm_sq ξ).add (hasSum_norm_sq η)).mul_left ε)).mul_left ‖f‖
  have h2 : vectorMean ξ f - vectorMean η f = ∑' t, (f t * ‖ξ t‖ ^ 2 - f t * ‖η t‖ ^ 2) := by
    rw [vectorMean_apply, vectorMean_apply]
    exact ((summable_mul_sq f ξ).tsum_sub (summable_mul_sq f η)).symm
  have h3 (t : Γ) : ‖f t * ‖ξ t‖ ^ 2 - f t * ‖η t‖ ^ 2‖ ≤
      ‖f‖ * (‖(ξ - η) t‖ ^ 2 / (2 * ε) + ε * (‖ξ t‖ ^ 2 + ‖η t‖ ^ 2)) := by
    rw [← mul_sub, norm_mul]
    refine mul_le_mul (lp.norm_apply_le_norm ENNReal.top_ne_zero f t) ?_ (norm_nonneg _)
      (norm_nonneg f)
    rw [lp.coeFn_sub, Pi.sub_apply]
    have h4 := abs_norm_sub_norm_le (ξ t) (η t)
    set a := ‖ξ t‖
    set b := ‖η t‖
    set c := ‖ξ t - η t‖
    have ha : 0 ≤ a := norm_nonneg _
    have hb : 0 ≤ b := norm_nonneg _
    have hc : 0 ≤ c := norm_nonneg _
    have h5 : ‖a ^ 2 - b ^ 2‖ ≤ c * (a + b) := by
      rw [Real.norm_eq_abs, sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg ha hb), mul_comm]
      exact mul_le_mul_of_nonneg_right h4 (add_nonneg ha hb)
    refine h5.trans ?_
    rw [div_add' _ _ _ (by positivity), le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (c - ε * (a + b)), sq_nonneg (ε * (a - b))]
  rw [h2, ← Real.norm_eq_abs]
  refine (tsum_of_norm_bounded h1 h3).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg f))
  rw [hξ, hη]
  have h4 : ‖ξ - η‖ ^ 2 / (2 * ε) ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg (ξ - η)]
  linarith

/-- **Invariant means from almost invariant vectors**: if [for each finite subset of Γ and ε > 0
some unit vector of ℓ²(Γ) is moved by less than ε](hyp:h), then [there is a left invariant mean on
the bounded functions](goal). -/
theorem exists_invariant_mean [Group Γ] (h : ∀ (Q : Finset Γ) (ε : ℝ), 0 < ε →
      ∃ ξ : lp (fun _ : Γ ↦ ℂ) 2, ‖ξ‖ = 1 ∧ ∀ g ∈ Q, ‖lTwoRegular Γ g ξ - ξ‖ < ε) :
    ∃ m : lp (fun _ : Γ ↦ ℝ) ∞ →L[ℝ] ℝ, m 1 = 1 ∧
      (∀ f : lp (fun _ : Γ ↦ ℝ) ∞, (∀ g, 0 ≤ f g) → 0 ≤ m f) ∧
      ∀ (g : Γ) (f h : lp (fun _ : Γ ↦ ℝ) ∞), (∀ t, h t = f (g⁻¹ * t)) → m h = m f := by
  classical
  have hpos (n : ℕ) : 0 < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
  choose ξ hξ1 hξ using fun i : Finset Γ × ℕ ↦ h i.1 _ (hpos i.2)
  let F : Ultrafilter (Finset Γ × ℕ) := Ultrafilter.of atTop
  have hF : (F : Filter (Finset Γ × ℕ)) ≤ atTop := Ultrafilter.of_le _
  let μ : Finset Γ × ℕ → WeakDual ℝ (lp (fun _ : Γ ↦ ℝ) ∞) := fun i ↦
    StrongDual.toWeakDual (vectorMean (ξ i))
  -- The limit exists by weak-star compactness of the unit ball.
  have hball (i) : μ i ∈ WeakDual.toStrongDual ⁻¹'
      Metric.closedBall (0 : StrongDual ℝ (lp (fun _ : Γ ↦ ℝ) ∞)) 1 := by
    refine mem_closedBall_zero_iff.mpr ((norm_vectorMean_le (ξ i)).trans_eq ?_)
    rw [hξ1, one_pow]
  obtain ⟨m, -, hm⟩ := (WeakDual.isCompact_closedBall (𝕜 := ℝ)
    (0 : StrongDual ℝ (lp (fun _ : Γ ↦ ℝ) ∞)) 1).ultrafilter_le_nhds (F.map μ)
      (tendsto_principal.mpr (Eventually.of_forall hball))
  have hlim (f : lp (fun _ : Γ ↦ ℝ) ∞) :
      Tendsto (fun i ↦ vectorMean (ξ i) f) F (nhds (m f)) :=
    ((WeakDual.eval_continuous f).tendsto m).comp hm
  refine ⟨WeakDual.toStrongDual m, ?_, fun f hf ↦ ?_, fun g f k hk ↦ ?_⟩
  · refine tendsto_nhds_unique (hlim 1) ?_
    simp only [vectorMean_one, hξ1, one_pow]
    exact tendsto_const_nhds
  · exact ge_of_tendsto' (hlim f) fun i ↦ vectorMean_nonneg (ξ i) hf
  · -- Translation of the function is translation of the vector.
    have h1 (i) : vectorMean (ξ i) k = vectorMean (lTwoRegular Γ g⁻¹ (ξ i)) f := by
      rw [vectorMean_apply, vectorMean_apply]
      refine (Equiv.mulLeft g).tsum_eq (fun t ↦ k t * ‖ξ i t‖ ^ 2) |>.symm.trans ?_
      refine tsum_congr fun t ↦ ?_
      rw [Equiv.coe_mulLeft, hk, inv_mul_cancel_left, lTwoRegular_apply, inv_inv]
    have h2 : Tendsto (fun i ↦ vectorMean (ξ i) k - vectorMean (ξ i) f) F (nhds 0) := by
      have h3 : Tendsto (fun i : Finset Γ × ℕ ↦ ‖f‖ * (3 * (1 / ((i.2 : ℝ) + 1)))) F (nhds 0) := by
        have h4 : Tendsto (fun i : Finset Γ × ℕ ↦ i.2) F atTop := by
          refine Tendsto.mono_left ?_ hF
          rw [← prod_atTop_atTop_eq]
          exact tendsto_snd
        have h5 := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp h4).const_mul 3
          |>.const_mul ‖f‖
        rwa [mul_zero, mul_zero] at h5
      refine squeeze_zero_norm' ?_ h3
      have h4 : ∀ᶠ i : Finset Γ × ℕ in F, g⁻¹ ∈ i.1 :=
        hF ((eventually_ge_atTop (({g⁻¹} : Finset Γ), 0)).mono fun i hi ↦
          hi.1 (Finset.mem_singleton_self _))
      filter_upwards [h4] with i hi
      rw [h1, Real.norm_eq_abs]
      exact abs_vectorMean_sub_le (by rw [LinearIsometryEquiv.norm_map, hξ1]) (hξ1 i) (hpos i.2)
        (hξ i _ hi) f
    exact sub_eq_zero.mp (tendsto_nhds_unique ((hlim k).sub (hlim f)) h2)

end Toolkit.Foundations.Operator
