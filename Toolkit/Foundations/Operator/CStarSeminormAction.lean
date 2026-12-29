module

public import Mathlib.Analysis.CStarAlgebra.Unitary.Span
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.Analysis.CStarAlgebra.Unitization

/-!
# C*-seminorms on involutive algebras without completeness

Let p be a C*-seminorm on an involutive complex algebra R, and let a unital C*-algebra C act on R by
linear maps which have adjoints for the pairing (x, y) ↦ x* y. Then p(c x) ≤ ‖c‖ p(x). The proof
uses only the C*-identity and the fact that a self-adjoint contraction is the mean of two unitaries,
so no completion of R is needed. As a consequence, a C*-seminorm on a C*-algebra is bounded by the
norm, and a C*-norm on a C*-algebra is the norm. -/

@[expose] public section

namespace Toolkit.Foundations.Operator

open scoped CStarAlgebra

/-- [A ring seminorm p](hyp:p) on an involutive complex algebra is a C*-seminorm if [it is
homogeneous](step:1), [invariant under the involution](step:2) and [satisfies the C*-identity
p(x* x) = p(x)²](step:3). -/
structure IsCStarSeminorm {R : Type*} [NonUnitalRing R] [Module ℂ R] [StarRing R]
    (p : RingSeminorm R) : Prop where
  map_smul (c : ℂ) (x : R) : p (c • x) = ‖c‖ * p x
  map_star (x : R) : p (star x) = p x
  map_star_mul_self (x : R) : p (star x * x) = p x * p x

section Action

variable {R : Type*} [NonUnitalRing R] [Module ℂ R] [StarRing R] {p : RingSeminorm R}
  {C : Type*} [CStarAlgebra C]

lemma IsCStarSeminorm.real_smul (hp : IsCStarSeminorm p) {r : ℝ} (hr : 0 ≤ r) (x : R) :
    p ((r : ℂ) • x) = r * p x := by
  rw [hp.map_smul, Complex.norm_real, Real.norm_of_nonneg hr]

/-- **Boundedness of an adjointable action**: let a unital C*-algebra C act on R by linear maps such
that [(c x)* y = x* (c* y)](hyp:hΦ). Then each C*-seminorm satisfies [p(c x) ≤ ‖c‖ p(x)](goal). -/
theorem IsCStarSeminorm.apply_le (hp : IsCStarSeminorm p) (Φ : C →ₐ[ℂ] Module.End ℂ R)
    (hΦ : ∀ c x y, star (Φ c x) * y = star x * Φ (star c) y) (c : C) (x : R) :
    p (Φ c x) ≤ ‖c‖ * p x := by
  -- The square identity, for all c.
  have hsq (c : C) (x : R) : p (Φ c x) * p (Φ c x) = p (star x * Φ (star c * c) x) := by
    rw [← hp.map_star_mul_self, hΦ, map_mul Φ, Module.End.mul_apply]
  -- Unitary elements preserve p.
  have hu (u : unitary C) (x : R) : p (Φ u x) = p x := by
    have h := hsq u x
    rw [Unitary.coe_star_mul_self, map_one, Module.End.one_apply, hp.map_star_mul_self] at h
    exact (mul_self_inj (apply_nonneg p _) (apply_nonneg p _)).mp h
  -- Self-adjoint contractions.
  let _ := CStarAlgebra.spectralOrder C
  let _ := CStarAlgebra.spectralOrderedRing C
  have h1 (a : selfAdjoint C) (ha : ‖a‖ ≤ 1) (x : R) : p (Φ (a : C) x) ≤ p x := by
    let u := selfAdjoint.unitarySelfAddISMul a ha
    have h2 : (a : C) = (2⁻¹ : ℂ) • ((u : C) + (star u : unitary C)) := by
      have h3 : (u : C) = (a : C) + Complex.I • CFC.sqrt (1 - (a : C) ^ 2) := rfl
      have h4 : ((star u : unitary C) : C) = (a : C) - Complex.I • CFC.sqrt (1 - (a : C) ^ 2) :=
        selfAdjoint.star_coe_unitarySelfAddISMul a ha
      rw [h3, h4, add_add_sub_cancel, ← two_smul ℂ, smul_smul, inv_mul_cancel₀ two_ne_zero,
        one_smul]
    rw [h2, _root_.map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, hp.map_smul]
    calc ‖(2⁻¹ : ℂ)‖ * p (Φ u x + Φ (star u : unitary C) x)
        ≤ ‖(2⁻¹ : ℂ)‖ * (p (Φ u x) + p (Φ (star u : unitary C) x)) :=
          mul_le_mul_of_nonneg_left (map_add_le_add p _ _) (norm_nonneg _)
      _ = p x := by
          rw [hu, hu, norm_inv, Complex.norm_two]
          ring
  -- Self-adjoint elements.
  have h5 {a : C} (ha : IsSelfAdjoint a) (x : R) : p (Φ a x) ≤ ‖a‖ * p x := by
    by_cases h0 : ‖a‖ = 0
    · rw [norm_eq_zero.mp h0, map_zero, LinearMap.zero_apply, map_zero, norm_zero, zero_mul]
    · have hpos : 0 < ‖a‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      let b : selfAdjoint C := ⟨((‖a‖⁻¹ : ℝ) : ℂ) • a, by
        rw [selfAdjoint.mem_iff, star_smul, ha.star_eq, Complex.star_def, Complex.conj_ofReal]⟩
      have hb : ‖b‖ ≤ 1 := by
        change ‖((‖a‖⁻¹ : ℝ) : ℂ) • a‖ ≤ 1
        rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ h0]
      have h6 : a = ((‖a‖ : ℝ) : ℂ) • (b : C) := by
        change a = ((‖a‖ : ℝ) : ℂ) • ((‖a‖⁻¹ : ℝ) : ℂ) • a
        rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ h0, Complex.ofReal_one, one_smul]
      calc p (Φ a x) = p (((‖a‖ : ℝ) : ℂ) • Φ (b : C) x) := by
            conv_lhs => rw [h6]
            rw [_root_.map_smul, LinearMap.smul_apply]
        _ = ‖a‖ * p (Φ (b : C) x) := hp.real_smul (norm_nonneg _) _
        _ ≤ ‖a‖ * p x := mul_le_mul_of_nonneg_left (h1 b hb x) (norm_nonneg _)
  -- The general case.
  refine abs_le_of_sq_le_sq' ?_ (mul_nonneg (norm_nonneg _) (apply_nonneg p x)) |>.2
  calc p (Φ c x) ^ 2 = p (star x * Φ (star c * c) x) := by rw [sq, hsq]
    _ ≤ p (star x) * p (Φ (star c * c) x) := map_mul_le_mul p _ _
    _ ≤ p x * (‖star c * c‖ * p x) := by
        rw [hp.map_star]
        exact mul_le_mul_of_nonneg_left (h5 (IsSelfAdjoint.star_mul_self c) x) (apply_nonneg p x)
    _ = (‖c‖ * p x) ^ 2 := by
        rw [CStarRing.norm_star_mul_self]
        ring

end Action

section Unitization

variable {A : Type*} [NonUnitalCStarAlgebra A]

/-- [The action of the unitisation on the algebra by left multiplication](goal). -/
noncomputable def unitizationAction (A : Type*) [NonUnitalCStarAlgebra A] :
    Unitization ℂ A →ₐ[ℂ] Module.End ℂ A :=
  Unitization.lift (NonUnitalAlgHom.lmul ℂ A)

lemma unitizationAction_apply (c : Unitization ℂ A) (x : A) :
    unitizationAction A c x = c.fst • x + c.snd * x := by
  change (Unitization.lift (NonUnitalAlgHom.lmul ℂ A) c) x = _
  rw [Unitization.lift_apply, NonUnitalAlgHom.toAlgHom_apply, LinearMap.add_apply,
    Module.algebraMap_end_apply]
  rfl

lemma unitizationAction_inr (a x : A) : unitizationAction A (a : Unitization ℂ A) x = a * x := by
  rw [unitizationAction_apply, Unitization.fst_inr, Unitization.snd_inr, zero_smul, zero_add]

lemma inr_unitizationAction (c : Unitization ℂ A) (x : A) :
    ((unitizationAction A c x : A) : Unitization ℂ A) = c * x := by
  refine Unitization.ext ?_ ?_
  · rw [Unitization.fst_inr, Unitization.fst_mul, Unitization.fst_inr, mul_zero]
  · rw [Unitization.snd_inr, Unitization.snd_mul, Unitization.fst_inr, Unitization.snd_inr,
      zero_smul, add_zero, unitizationAction_apply]

lemma star_unitizationAction_mul (c : Unitization ℂ A) (x y : A) :
    star (unitizationAction A c x) * y = star x * unitizationAction A (star c) y := by
  refine Unitization.inr_injective (R := ℂ) ?_
  rw [Unitization.inr_mul, Unitization.inr_star, inr_unitizationAction, Unitization.inr_mul,
    Unitization.inr_star, inr_unitizationAction, star_mul, mul_assoc]

/-- [For a self-adjoint element a and 0 < r < ‖a‖](hyp:ha,hr,hra), [there are a nonzero self-adjoint
element h and an element k of the unitisation with ‖k‖ ≤ 1/r and h = k (a h)](goal). -/
theorem exists_local_inverse {a : A} (ha : IsSelfAdjoint a) {r : ℝ} (hr : 0 < r) (hra : r < ‖a‖) :
    ∃ (h : A) (k : Unitization ℂ A), h ≠ 0 ∧ ‖k‖ ≤ r⁻¹ ∧ unitizationAction A k (a * h) = h := by
  let f : ℝ → ℝ := fun t ↦ max (|t| - r) 0
  let g : ℝ → ℝ := fun t ↦ t / max |t| r ^ 2
  have hpos (t : ℝ) : 0 < max |t| r := lt_max_of_lt_right hr
  have hf : Continuous f := by fun_prop
  have hg : Continuous g :=
    continuous_id.div (by fun_prop) fun t ↦ (pow_pos (hpos t) 2).ne'
  have hf0 : f 0 = 0 := by simp only [f, abs_zero, zero_sub, max_eq_right_iff]; linarith
  have ha' : IsSelfAdjoint (a : Unitization ℂ A) := ha.inr ℂ
  have hh : ((cfcₙ f a : A) : Unitization ℂ A) = cfc f (a : Unitization ℂ A) :=
    Unitization.real_cfcₙ_eq_cfc_inr a f hf0
  refine ⟨cfcₙ f a, cfc g (a : Unitization ℂ A), fun h0 ↦ ?_, ?_, ?_⟩
  · -- The norm of a or its negative belongs to the spectrum.
    rw [h0, Unitization.inr_zero] at hh
    have h1 : ∀ t ∈ spectrum ℝ (a : Unitization ℂ A), f t = 0 := by
      intro t ht
      have h2 := norm_apply_le_norm_cfc f (a : Unitization ℂ A) ht hf.continuousOn ha'
      rw [← hh, norm_zero] at h2
      exact norm_le_zero_iff.mp h2
    have hn : ‖(a : Unitization ℂ A)‖ = ‖a‖ := Unitization.norm_inr a
    have h3 : f ‖a‖ = 0 := by
      obtain h | h := CStarAlgebra.norm_or_neg_norm_mem_spectrum ha'
      · rw [hn] at h
        exact h1 _ h
      · rw [hn] at h
        have h4 := h1 _ h
        simp only [f, abs_neg] at h4 ⊢
        exact h4
    simp only [f, abs_norm, max_eq_right_iff] at h3
    linarith
  · refine norm_cfc_le (inv_nonneg.mpr hr.le) fun t _ ↦ ?_
    have h1 := hpos t
    rw [norm_div, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos h1, sq, ← div_div]
    calc |t| / max |t| r / max |t| r ≤ 1 / max |t| r :=
          div_le_div_of_nonneg_right ((div_le_one h1).mpr (le_max_left _ _)) h1.le
      _ ≤ r⁻¹ := by
          rw [one_div]
          exact inv_anti₀ hr (le_max_right _ _)
  · refine Unitization.inr_injective (R := ℂ) ?_
    have h1 : cfc g (a : Unitization ℂ A) * (a : Unitization ℂ A) =
        cfc (fun t ↦ g t * t) (a : Unitization ℂ A) := by
      rw [cfc_mul g (fun t ↦ t) (a : Unitization ℂ A) hg.continuousOn continuousOn_id,
        cfc_id' ℝ (a : Unitization ℂ A)]
    rw [inr_unitizationAction, Unitization.inr_mul, hh, ← mul_assoc, h1,
      ← cfc_mul (fun t ↦ g t * t) f _ (hg.mul continuous_id).continuousOn hf.continuousOn]
    refine cfc_congr fun t _ ↦ ?_
    simp only [f, g]
    obtain h2 | h2 := le_total |t| r
    · rw [max_eq_right (sub_nonpos.mpr h2), mul_zero]
    · rw [max_eq_left h2, div_mul_eq_mul_div, ← sq, ← sq_abs t, div_self, one_mul]
      exact (pow_pos (hr.trans_le h2) 2).ne'

/-- [A C*-seminorm on a C*-algebra](hyp:hp) [is bounded by the norm](goal). -/
theorem IsCStarSeminorm.le_norm {p : RingSeminorm A} (hp : IsCStarSeminorm p) (a : A) :
    p a ≤ ‖a‖ := by
  by_cases h0 : p a = 0
  · rw [h0]
    exact norm_nonneg a
  · have h1 := hp.apply_le (unitizationAction A) star_unitizationAction_mul
      (star a : Unitization ℂ A) a
    rw [← Unitization.inr_star, unitizationAction_inr, hp.map_star_mul_self, Unitization.norm_inr,
      norm_star] at h1
    exact le_of_mul_le_mul_right h1 (lt_of_le_of_ne (apply_nonneg p a) (Ne.symm h0))

/-- **Uniqueness of the C*-norm**: [a C*-seminorm on a C*-algebra](hyp:hp) [which vanishes only at
zero](hyp:h0) [is the norm](goal). -/
theorem IsCStarSeminorm.eq_norm {p : RingSeminorm A} (hp : IsCStarSeminorm p)
    (h0 : ∀ a, p a = 0 → a = 0) (a : A) : p a = ‖a‖ := by
  refine le_antisymm (hp.le_norm a) ?_
  -- Self-adjoint elements.
  have h1 {a : A} (ha : IsSelfAdjoint a) : ‖a‖ ≤ p a := by
    refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
    obtain hr0 | hr0 := le_or_gt r 0
    · exact hr0.trans (apply_nonneg p a)
    · obtain ⟨h, k, hh, hk, he⟩ := exists_local_inverse ha hr0 hr
      have h2 : p h ≤ r⁻¹ * (p a * p h) := by
        calc p h = p (unitizationAction A k (a * h)) := by rw [he]
          _ ≤ ‖k‖ * p (a * h) := hp.apply_le _ star_unitizationAction_mul k _
          _ ≤ r⁻¹ * (p a * p h) := mul_le_mul hk (map_mul_le_mul p _ _) (apply_nonneg p _)
              (inv_nonneg.mpr hr0.le)
      have h3 : 0 < p h := lt_of_le_of_ne (apply_nonneg p h) fun h ↦ hh (h0 _ h.symm)
      rw [← mul_assoc] at h2
      have h4 : 1 ≤ r⁻¹ * p a := le_of_mul_le_mul_right ((one_mul (p h)).trans_le h2) h3
      rwa [inv_mul_eq_div, le_div_iff₀ hr0, one_mul] at h4
  refine abs_le_of_sq_le_sq' ?_ (apply_nonneg p a) |>.2
  rw [sq, sq, ← CStarRing.norm_star_mul_self, ← hp.map_star_mul_self]
  exact h1 (IsSelfAdjoint.star_mul_self a)

end Unitization

end Toolkit.Foundations.Operator
