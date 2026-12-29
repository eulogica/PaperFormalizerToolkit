module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
public import Toolkit.Foundations.Operator.CompactsInRange
public import Toolkit.Staging.CStarTensorNorms.NormExcision

/-!
# Flat cutoffs of positive elements

For a positive element k of a unital C*-algebra and r > 0 the function t / max(t, r) gives a
contraction F = F(k), and the function max(t - r, 0) gives an element G = G(k) with F G = G = G F.
If the norm of k in a representation is larger than r, then the image of G is not zero. These
elements are used to find elements which act as units on parts of a hereditary subalgebra. -/

@[expose] public section

namespace Toolkit.Staging.GlimmTower

open Toolkit.Foundations.Operator
open scoped InnerProductSpace

universe u v

variable {A : Type u} [CStarAlgebra A]

/-- [An element is positive](goal) if [it is self-adjoint](step:1) and [its spectrum consists of
nonnegative numbers](step:2). No order on the algebra is used. -/
def IsPos (k : A) : Prop := IsSelfAdjoint k ∧ ∀ t ∈ spectrum ℝ k, 0 ≤ t

/-- [The elements x*x are positive](goal). -/
lemma isPos_star_mul_self (x : A) : IsPos (star x * x) :=
  ⟨.star_mul_self x, spectrum_star_mul_self_nonneg⟩

/-- [The value of a function with nonnegative values](hyp:hf) at [a self-adjoint element](hyp:hk)
[is positive](goal). -/
lemma isPos_cfc {f : ℝ → ℝ} (hf : ∀ t, 0 ≤ f t) (hfc : Continuous f) {k : A}
    (hk : IsSelfAdjoint k) : IsPos (cfc f k) := by
  refine ⟨cfc_predicate _ _, fun t ht ↦ ?_⟩
  rw [cfc_map_spectrum f k hk hfc.continuousOn] at ht
  obtain ⟨s, -, rfl⟩ := ht
  exact hf s

/-- The function t / max(t, r). -/
noncomputable def flatTop (r t : ℝ) : ℝ := t * invAbove r t

lemma continuous_flatTop {r : ℝ} (hr : 0 < r) : Continuous (flatTop r) :=
  continuous_id.mul (continuous_invAbove hr)

lemma flatTop_zero (r : ℝ) : flatTop r 0 = 0 := by simp [flatTop]

lemma invAbove_nonneg {r : ℝ} (hr : 0 < r) (t : ℝ) : 0 ≤ invAbove r t :=
  inv_nonneg.mpr (hr.le.trans (le_max_right t r))

lemma invAbove_le {r : ℝ} (hr : 0 < r) (t : ℝ) : invAbove r t ≤ r⁻¹ :=
  inv_anti₀ hr (le_max_right t r)

lemma flatTop_nonneg {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) : 0 ≤ flatTop r t :=
  mul_nonneg ht (invAbove_nonneg hr t)

lemma flatTop_le_one {r t : ℝ} (hr : 0 < r) : flatTop r t ≤ 1 := by
  have h1 : 0 < max t r := lt_of_lt_of_le hr (le_max_right t r)
  rw [flatTop, invAbove, ← div_eq_mul_inv, div_le_one h1]
  exact le_max_left t r

lemma flatTop_mul_cutBelow {r : ℝ} (hr : 0 < r) (t : ℝ) :
    flatTop r t * cutBelow r t = cutBelow r t := by
  simp only [flatTop, invAbove, cutBelow]
  rcases le_total t r with h | h
  · rw [max_eq_right (by linarith : t - r ≤ 0), mul_zero]
  · rw [max_eq_left h, mul_inv_cancel₀ (by linarith), one_mul]

/-- The element t / max(t, r) at t = k. -/
noncomputable def flat (r : ℝ) (k : A) : A := cfc (flatTop r) k

/-- The element 1 / max(t, r) at t = k. -/
noncomputable def invFlat (r : ℝ) (k : A) : A := cfc (invAbove r) k

/-- The element max(t - r, 0) at t = k. -/
noncomputable def cut (r : ℝ) (k : A) : A := cfc (cutBelow r) k

section

variable {r : ℝ} (hr : 0 < r) {k : A} (hk : IsSelfAdjoint k)

lemma isSelfAdjoint_flat (r : ℝ) (k : A) : IsSelfAdjoint (flat r k) := cfc_predicate _ _

lemma isSelfAdjoint_invFlat (r : ℝ) (k : A) : IsSelfAdjoint (invFlat r k) := cfc_predicate _ _

lemma isPos_cut (r : ℝ) {k : A} (hk : IsSelfAdjoint k) : IsPos (cut r k) :=
  isPos_cfc (fun _ ↦ le_max_right _ _) (continuous_cutBelow r) hk

include hr hk

lemma flat_eq_mul : flat r k = k * invFlat r k := by
  have h1 := (continuous_invAbove hr).continuousOn (s := spectrum ℝ k)
  conv_rhs => rw [← cfc_id' ℝ k]
  rw [invFlat, cfc_id' ℝ k]
  conv_rhs => enter [1]; rw [← cfc_id' ℝ k]
  rw [← cfc_mul (fun t : ℝ ↦ t) (invAbove r) k]
  rfl

lemma flat_eq_mul' : flat r k = invFlat r k * k := by
  have h1 := congrArg star (flat_eq_mul hr hk)
  rwa [star_mul, (isSelfAdjoint_flat r k).star_eq, (isSelfAdjoint_invFlat r k).star_eq,
    hk.star_eq] at h1

omit hk in
lemma norm_invFlat_le : ‖invFlat r k‖ ≤ r⁻¹ := by
  refine norm_cfc_le (inv_nonneg.mpr hr.le) fun t _ ↦ ?_
  rw [Real.norm_of_nonneg (invAbove_nonneg hr t)]
  exact invAbove_le hr t

omit hk in
lemma flat_mul_cut : flat r k * cut r k = cut r k := by
  have h1 := (continuous_flatTop hr).continuousOn (s := spectrum ℝ k)
  have h2 := (continuous_cutBelow r).continuousOn (s := spectrum ℝ k)
  rw [flat, cut, ← cfc_mul (flatTop r) (cutBelow r) k]
  exact cfc_congr fun t _ ↦ flatTop_mul_cutBelow hr t

lemma cut_mul_flat : cut r k * flat r k = cut r k := by
  have h1 := congrArg star (flat_mul_cut (k := k) hr)
  rwa [star_mul, (isSelfAdjoint_flat r k).star_eq, (isPos_cut r hk).1.star_eq] at h1

/-- [The element G(k) is a multiple of k](goal). -/
lemma cut_eq_mul : cut r k = k * (invFlat r k * cut r k) := by
  rw [← mul_assoc, ← flat_eq_mul hr hk, flat_mul_cut hr]

/-- [The element G(k) is a multiple of k](goal), with the factors in the other order. -/
lemma cut_eq_mul' : cut r k = cut r k * invFlat r k * k := by
  rw [mul_assoc, ← flat_eq_mul' hr hk, cut_mul_flat hr hk]

end

lemma norm_flat_le {r : ℝ} (hr : 0 < r) {k : A} (hk : IsPos k) : ‖flat r k‖ ≤ 1 := by
  refine norm_cfc_le zero_le_one fun t ht ↦ ?_
  rw [Real.norm_of_nonneg (flatTop_nonneg hr (hk.2 t ht))]
  exact flatTop_le_one hr

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (ρ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H))

/-- If [the norm of k in a representation is larger than r](hyp:hrk), then [the image of G(k) is not
zero](goal). -/
lemma map_cut_ne_zero {r : ℝ} (hr : 0 < r) {k : A} (hk : IsPos k) (hrk : r < ‖ρ k‖) :
    ρ (cut r k) ≠ 0 := by
  intro h
  let D : A := cfc (fun t : ℝ ↦ min t r) k
  have h1 : k = D + cut r k := by
    have h2 := (continuous_cutBelow r).continuousOn (s := spectrum ℝ k)
    have h3 : ContinuousOn (fun t : ℝ ↦ min t r) (spectrum ℝ k) := by fun_prop
    conv_lhs => rw [← cfc_id' ℝ k hk.1]
    rw [cut, ← cfc_add k (fun t : ℝ ↦ min t r) (cutBelow r)]
    refine cfc_congr fun t _ ↦ ?_
    simp only [cutBelow]
    rcases le_total t r with h4 | h4
    · rw [min_eq_left h4, max_eq_right (by linarith), add_zero]
    · rw [min_eq_right h4, max_eq_left (by linarith)]; ring
  have h2 : ‖D‖ ≤ r := by
    refine norm_cfc_le hr.le fun t ht ↦ ?_
    rw [Real.norm_of_nonneg (le_min (hk.2 t ht) hr.le)]
    exact min_le_right _ _
  have h3 : ρ k = ρ D := by
    conv_lhs => rw [h1, map_add, h, add_zero]
  rw [h3] at hrk
  exact absurd (hrk.trans_le ((NonUnitalStarAlgHom.norm_apply_le ρ D).trans h2)) (lt_irrefl _)

/-- An element y with [c y = y = y c](goal). Such elements form a hereditary subalgebra if c is
self-adjoint. -/
def Under (c y : A) : Prop := c * y = y ∧ y * c = y

variable {ρ}

lemma Under.star {c y : A} (hc : IsSelfAdjoint c) (hy : Under c y) : Under c (star y) := by
  constructor
  · rw [← hc.star_eq, ← star_mul, hy.2]
  · rw [← hc.star_eq, ← star_mul, hy.1]

lemma Under.mul_mul {c x z : A} (hx : Under c x) (hz : Under c z) (y : A) :
    Under c (x * y * z) :=
  ⟨by rw [← mul_assoc, ← mul_assoc, hx.1], by rw [mul_assoc, hz.2]⟩

lemma Under.mul {c x z : A} (hx : Under c x) (hz : Under c z) : Under c (x * z) :=
  ⟨by rw [← mul_assoc, hx.1], by rw [mul_assoc, hz.2]⟩

lemma Under.trans {c c' y : A} (hc : Under c c') (hy : Under c' y) : Under c y :=
  ⟨by rw [← hy.1, ← mul_assoc, hc.1], by rw [← hy.2, mul_assoc, hc.2]⟩

lemma Under.sub {c x z : A} (hx : Under c x) (hz : Under c z) : Under c (x - z) :=
  ⟨by rw [mul_sub, hx.1, hz.1], by rw [sub_mul, hx.2, hz.2]⟩

lemma Under.smul {c x : A} (hx : Under c x) (a : ℂ) : Under c (a • x) :=
  ⟨by rw [mul_smul_comm, hx.1], by rw [smul_mul_assoc, hx.2]⟩

lemma Under.flat {c k : A} (hck : Under c k) {r : ℝ} (hr : 0 < r) (hk : IsSelfAdjoint k) :
    Under c (flat r k) :=
  ⟨by rw [flat_eq_mul hr hk, ← mul_assoc, hck.1], by rw [flat_eq_mul' hr hk, mul_assoc, hck.2]⟩

lemma Under.cut {c k : A} (hck : Under c k) {r : ℝ} (hr : 0 < r) (hk : IsSelfAdjoint k) :
    Under c (cut r k) :=
  ⟨by rw [cut_eq_mul hr hk, ← mul_assoc, hck.1], by rw [cut_eq_mul' hr hk, mul_assoc, hck.2]⟩

lemma under_flat_cut {r : ℝ} (hr : 0 < r) {k : A} (hk : IsSelfAdjoint k) :
    Under (flat r k) (cut r k) := ⟨flat_mul_cut hr, cut_mul_flat hr hk⟩

/-- [An element acts as a unit on an element which is not zero in the representation](goal). -/
def Supports (ρ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (c : A) : Prop := ∃ y, Under c y ∧ ρ y ≠ 0

/-- For [a positive element which is not zero in a representation](hyp:hk,h0) [the flat cutoffs at
levels below its norm act as units on elements which are not zero in the representation](goal). -/
lemma supports_flat {r : ℝ} (hr : 0 < r) {k : A} (hk : IsPos k) (hrk : r < ‖ρ k‖) :
    Supports ρ (flat r k) := ⟨cut r k, under_flat_cut hr hk.1, map_cut_ne_zero ρ hr hk hrk⟩

end Toolkit.Staging.GlimmTower
