module

public import Toolkit.Foundations.Operator.CStarSeminormAction
public import Toolkit.Foundations.Operator.NuclearTensorNorm
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# C*-norms on the algebraic tensor product are cross norms

Let A and D be C*-algebras, possibly without unit. The unitisations of A and D act on the algebraic
tensor product A ⊗ D, and each C*-seminorm p on A ⊗ D satisfies p(c x) ≤ ‖c‖ p(x) for these actions.
It follows that p(a ⊗ d) ≤ ‖a‖ ‖d‖, with equality if p is a norm.
-/

@[expose] public section

namespace Toolkit.Foundations.Operator.Nuclearity

open scoped TensorProduct CStarAlgebra

variable {A D : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra D]

lemma IsCStarTensorNorm.isCStarSeminorm {p : RingNorm (A ⊗[ℂ] D)} (hp : IsCStarTensorNorm p) :
    IsCStarSeminorm p.toRingSeminorm :=
  ⟨hp.1, hp.2.1, hp.2.2⟩

/-- [The action of the unitisation of A on A ⊗ D](goal). -/
noncomputable def leftUnitizationAction (A D : Type*) [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra D] : Unitization ℂ A →ₐ[ℂ] Module.End ℂ (A ⊗[ℂ] D) :=
  (Module.End.rTensorAlgHom ℂ A D).comp (unitizationAction A)

/-- [The action of the unitisation of D on A ⊗ D](goal). -/
noncomputable def rightUnitizationAction (A D : Type*) [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra D] : Unitization ℂ D →ₐ[ℂ] Module.End ℂ (A ⊗[ℂ] D) :=
  (Module.End.lTensorAlgHom ℂ D A).comp (unitizationAction D)

lemma leftUnitizationAction_tmul (c : Unitization ℂ A) (a : A) (d : D) :
    leftUnitizationAction A D c (a ⊗ₜ d) = unitizationAction A c a ⊗ₜ d :=
  rfl

lemma rightUnitizationAction_tmul (c : Unitization ℂ D) (a : A) (d : D) :
    rightUnitizationAction A D c (a ⊗ₜ d) = a ⊗ₜ unitizationAction D c d :=
  rfl

lemma star_leftUnitizationAction_mul (c : Unitization ℂ A) (x y : A ⊗[ℂ] D) :
    star (leftUnitizationAction A D c x) * y = star x * leftUnitizationAction A D (star c) y := by
  induction x with
  | zero => simp only [map_zero, star_zero, zero_mul]
  | add x x' h h' => simp only [map_add, star_add, add_mul, h, h']
  | tmul a d =>
    induction y with
    | zero => simp only [map_zero, mul_zero]
    | add y y' h h' => simp only [map_add, mul_add, h, h']
    | tmul a' d' =>
      rw [leftUnitizationAction_tmul, leftUnitizationAction_tmul, TensorProduct.star_tmul,
        TensorProduct.star_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, star_unitizationAction_mul]

lemma star_rightUnitizationAction_mul (c : Unitization ℂ D) (x y : A ⊗[ℂ] D) :
    star (rightUnitizationAction A D c x) * y =
      star x * rightUnitizationAction A D (star c) y := by
  induction x with
  | zero => simp only [map_zero, star_zero, zero_mul]
  | add x x' h h' => simp only [map_add, star_add, add_mul, h, h']
  | tmul a d =>
    induction y with
    | zero => simp only [map_zero, mul_zero]
    | add y y' h h' => simp only [map_add, mul_add, h, h']
    | tmul a' d' =>
      rw [rightUnitizationAction_tmul, rightUnitizationAction_tmul, TensorProduct.star_tmul,
        TensorProduct.star_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, star_unitizationAction_mul]

/-- [The tensor product of two nonzero vectors](hyp:hv,hw) [is not zero](goal). -/
lemma tmul_ne_zero {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {v : V} {w : W} (hv : v ≠ 0) (hw : w ≠ 0) : v ⊗ₜ[ℂ] w ≠ 0 := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℂ hv
  intro h
  have h1 := congrArg (fun z ↦ TensorProduct.lid ℂ W (f.rTensor W z)) h
  simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, map_zero, hf, one_smul] at h1
  exact hw h1

variable {p : RingSeminorm (A ⊗[ℂ] D)}

/-- [A C*-seminorm on A ⊗ D](hyp:hp) satisfies [p(c x) ≤ ‖c‖ p(x) for the unitisation of A](goal).
-/
theorem _root_.Toolkit.Foundations.Operator.IsCStarSeminorm.left_le (hp : IsCStarSeminorm p)
    (c : Unitization ℂ A) (x : A ⊗[ℂ] D) : p (leftUnitizationAction A D c x) ≤ ‖c‖ * p x :=
  hp.apply_le _ star_leftUnitizationAction_mul c x

/-- [A C*-seminorm on A ⊗ D](hyp:hp) satisfies [p(c x) ≤ ‖c‖ p(x) for the unitisation of D](goal).
-/
theorem _root_.Toolkit.Foundations.Operator.IsCStarSeminorm.right_le (hp : IsCStarSeminorm p)
    (c : Unitization ℂ D) (x : A ⊗[ℂ] D) : p (rightUnitizationAction A D c x) ≤ ‖c‖ * p x :=
  hp.apply_le _ star_rightUnitizationAction_mul c x

/-- [A C*-seminorm on A ⊗ D](hyp:hp) satisfies [p(a ⊗ d) ≤ ‖a‖ ‖d‖](goal). -/
theorem _root_.Toolkit.Foundations.Operator.IsCStarSeminorm.tmul_le (hp : IsCStarSeminorm p)
    (a : A) (d : D) : p (a ⊗ₜ d) ≤ ‖a‖ * ‖d‖ := by
  by_cases h0 : p (a ⊗ₜ d) = 0
  · rw [h0]
    positivity
  · have h1 : star (a ⊗ₜ[ℂ] d) * a ⊗ₜ d = leftUnitizationAction A D (star a : A)
        (rightUnitizationAction A D (star d : D) (a ⊗ₜ d)) := by
      rw [rightUnitizationAction_tmul, leftUnitizationAction_tmul, unitizationAction_inr,
        unitizationAction_inr, TensorProduct.star_tmul, Algebra.TensorProduct.tmul_mul_tmul]
    have h2 : p (a ⊗ₜ d) * p (a ⊗ₜ d) ≤ ‖a‖ * ‖d‖ * p (a ⊗ₜ d) := by
      rw [← hp.map_star_mul_self, h1, mul_assoc]
      refine (hp.left_le _ _).trans ?_
      rw [Unitization.norm_inr, norm_star]
      refine mul_le_mul_of_nonneg_left ((hp.right_le _ _).trans ?_) (norm_nonneg _)
      rw [Unitization.norm_inr, norm_star]
    exact le_of_mul_le_mul_right h2 (lt_of_le_of_ne (apply_nonneg p _) (Ne.symm h0))

/-- **C*-norms are cross norms**: [a C*-seminorm on A ⊗ D](hyp:hp) [which vanishes only at
zero](hyp:h0) satisfies [p(a ⊗ d) = ‖a‖ ‖d‖](goal). -/
theorem _root_.Toolkit.Foundations.Operator.IsCStarSeminorm.tmul_eq (hp : IsCStarSeminorm p)
    (h0 : ∀ x, p x = 0 → x = 0) (a : A) (d : D) : p (a ⊗ₜ d) = ‖a‖ * ‖d‖ := by
  refine le_antisymm (hp.tmul_le a d) ?_
  -- Self-adjoint elements.
  have h1 {a : A} {d : D} (ha : IsSelfAdjoint a) (hd : IsSelfAdjoint d) :
      ‖a‖ * ‖d‖ ≤ p (a ⊗ₜ d) := by
    have h2 {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hra : r < ‖a‖) (hsd : s < ‖d‖) :
        r * s ≤ p (a ⊗ₜ d) := by
      obtain ⟨a', k, ha', hk, hka⟩ := exists_local_inverse ha hr hra
      obtain ⟨d', l, hd', hl, hld⟩ := exists_local_inverse hd hs hsd
      have h3 : (a' ⊗ₜ[ℂ] d') = leftUnitizationAction A D k (rightUnitizationAction A D l
          (a ⊗ₜ d * a' ⊗ₜ d')) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, rightUnitizationAction_tmul,
          leftUnitizationAction_tmul, hka, hld]
      have h4 : p (a' ⊗ₜ d') ≤ r⁻¹ * (s⁻¹ * (p (a ⊗ₜ d) * p (a' ⊗ₜ d'))) := by
        conv_lhs => rw [h3]
        refine (hp.left_le _ _).trans (mul_le_mul hk ?_ (apply_nonneg p _) (inv_nonneg.mpr hr.le))
        exact (hp.right_le _ _).trans
          (mul_le_mul hl (map_mul_le_mul p _ _) (apply_nonneg p _) (inv_nonneg.mpr hs.le))
      have h5 : a' ⊗ₜ[ℂ] d' ≠ 0 := tmul_ne_zero ha' hd'
      have h6 : 0 < p (a' ⊗ₜ d') := lt_of_le_of_ne (apply_nonneg p _) fun h ↦ h5 (h0 _ h.symm)
      have h7 : p (a' ⊗ₜ d') * (r * s) ≤ p (a' ⊗ₜ d') * p (a ⊗ₜ d) := by
        calc p (a' ⊗ₜ d') * (r * s)
            ≤ r⁻¹ * (s⁻¹ * (p (a ⊗ₜ d) * p (a' ⊗ₜ d'))) * (r * s) :=
              mul_le_mul_of_nonneg_right h4 (by positivity)
          _ = p (a' ⊗ₜ d') * p (a ⊗ₜ d) := by field_simp
      exact le_of_mul_le_mul_left h7 h6
    obtain ha0 | ha0 := (norm_nonneg a).eq_or_lt
    · rw [← ha0, zero_mul]
      exact apply_nonneg p _
    obtain hd0 | hd0 := (norm_nonneg d).eq_or_lt
    · rw [← hd0, mul_zero]
      exact apply_nonneg p _
    have h8 (n : ℕ) : (‖a‖ * (1 - 1 / (n + 2 : ℝ))) * (‖d‖ * (1 - 1 / (n + 2 : ℝ))) ≤
        p (a ⊗ₜ d) := by
      have h9 : 0 < 1 / (n + 2 : ℝ) := by positivity
      have h10 : 1 / (n + 2 : ℝ) < 1 := by
        rw [div_lt_one (by positivity)]
        linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      refine h2 (mul_pos ha0 (by linarith)) (mul_pos hd0 (by linarith)) ?_ ?_
      · nlinarith
      · nlinarith
    have h11 : Filter.Tendsto (fun n : ℕ ↦ (‖a‖ * (1 - 1 / (n + 2 : ℝ))) *
        (‖d‖ * (1 - 1 / (n + 2 : ℝ)))) Filter.atTop (nhds ((‖a‖ * (1 - 0)) * (‖d‖ * (1 - 0)))) := by
      have h12 : Filter.Tendsto (fun n : ℕ ↦ 1 / (n + 2 : ℝ)) Filter.atTop (nhds 0) := by
        have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (Filter.tendsto_add_atTop_nat 1)
        refine this.congr fun n ↦ ?_
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
        ring
      exact ((h12.const_sub 1).const_mul _).mul ((h12.const_sub 1).const_mul _)
    simpa only [sub_zero, mul_one] using le_of_tendsto h11 (Filter.Eventually.of_forall h8)
  refine abs_le_of_sq_le_sq' ?_ (apply_nonneg p _) |>.2
  have h2 := h1 (IsSelfAdjoint.star_mul_self a) (IsSelfAdjoint.star_mul_self d)
  rw [CStarRing.norm_star_mul_self, CStarRing.norm_star_mul_self] at h2
  calc (‖a‖ * ‖d‖) ^ 2 = ‖a‖ * ‖a‖ * (‖d‖ * ‖d‖) := by ring
    _ ≤ p ((star a * a) ⊗ₜ (star d * d)) := h2
    _ = p (a ⊗ₜ d) ^ 2 := by
      rw [sq, ← hp.map_star_mul_self, TensorProduct.star_tmul,
        Algebra.TensorProduct.tmul_mul_tmul]

end Toolkit.Foundations.Operator.Nuclearity
