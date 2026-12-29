module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.Hom
public import Mathlib.Analysis.Normed.Group.ControlledClosure

/-!
# Lifts of minimal norm along \*-homomorphisms, and closed ranges

Every element of the range of a \*-homomorphism φ between C\*-algebras is the image of an element of
the same norm. For a = φ(x), of norm r > 0, one takes xk(x\*x), where k(t) = 1 for t ≤ r² and
k(t) = r/√t for t ≥ r²; no quotient algebra is used. It follows that the range is closed.

The results are in G. J. Murphy, *C\*-Algebras and Operator Theory* (1990), Section 3.1,
Theorems 3.1.4 to 3.1.6, where they come from the quotient by the kernel.
-/

@[expose] public section

namespace Toolkit.Foundations.Operator

universe u v

variable {A : Type u} {B : Type v} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- The function k(t) - 1, where k(t) = 1 for t ≤ r² and k(t) = r/√t for t ≥ r². -/
noncomputable def liftCutoff (r t : ℝ) : ℝ := r / √(max t (r ^ 2)) - 1

lemma continuous_liftCutoff {r : ℝ} (hr : 0 < r) : Continuous (liftCutoff r) := by
  unfold liftCutoff
  refine (continuous_const.div (by fun_prop) fun t ↦ ?_).sub continuous_const
  exact (Real.sqrt_pos.mpr (lt_of_lt_of_le (by positivity) (le_max_right t (r ^ 2)))).ne'

lemma liftCutoff_of_le {r t : ℝ} (hr : 0 < r) (ht : t ≤ r ^ 2) : liftCutoff r t = 0 := by
  rw [liftCutoff, max_eq_right ht, Real.sqrt_sq hr.le, div_self hr.ne', sub_self]

lemma mul_one_add_liftCutoff_sq_le {r t : ℝ} (hr : 0 < r) :
    t * (1 + liftCutoff r t) ^ 2 ≤ r ^ 2 := by
  have hm : 0 < max t (r ^ 2) := lt_of_lt_of_le (by positivity) (le_max_right t (r ^ 2))
  have h1 : (1 + liftCutoff r t) ^ 2 = r ^ 2 / max t (r ^ 2) := by
    rw [liftCutoff, add_sub_cancel, div_pow, Real.sq_sqrt hm.le]
  rw [h1, mul_div_assoc', div_le_iff₀ hm, mul_comm]
  exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)

/-- **Lifts of minimal norm**: [every value of a \*-homomorphism](hyp:φ,x) [is the value at an
element of the same norm](goal). -/
theorem exists_apply_eq_norm_eq (φ : A →⋆ₙₐ[ℂ] B) (x : A) :
    ∃ y : A, φ y = φ x ∧ ‖y‖ = ‖φ x‖ := by
  rcases eq_or_ne (φ x) 0 with h0 | h0
  · exact ⟨0, by simp [h0], by simp [h0]⟩
  have hr : 0 < ‖φ x‖ := norm_pos_iff.mpr h0
  set r := ‖φ x‖ with hrdef
  let g := liftCutoff r
  have hg : Continuous g := continuous_liftCutoff hr
  have hg0 : g 0 = 0 := liftCutoff_of_le hr (by positivity)
  let h : A := star x * x
  have hh : IsSelfAdjoint h := .star_mul_self x
  let m : A := cfcₙ g h
  have hm : star m = m := (cfcₙ_predicate g h : IsSelfAdjoint _).star_eq
  let y := x + x * m
  have hφm : φ m = 0 := by
    have h1 : φ m = cfcₙ g (φ h) := by
      let _ := NonUnitalStarAlgHom.instContinuousLinearMapClassComplex (F := A →⋆ₙₐ[ℂ] B)
      exact (φ.restrictScalars ℝ).map_cfcₙ g h hg.continuousOn hg0 (map_continuous φ) hh
        (hh.map φ)
    rw [h1]
    have h2 : φ h = star (φ x) * φ x := by simp [h, map_star]
    have h3 : cfcₙ g (φ h) = cfcₙ (fun _ : ℝ ↦ (0 : ℝ)) (φ h) := by
      refine cfcₙ_congr fun t ht ↦ liftCutoff_of_le hr ?_
      have h4 := NonUnitalIsometricContinuousFunctionalCalculus.norm_quasispectrum_le (φ h) ht
        (hh.map φ)
      rw [h2, CStarRing.norm_star_mul_self, ← hrdef, Real.norm_eq_abs] at h4
      nlinarith [le_abs_self t]
    rw [h3, cfcₙ_const_zero]
  have hφy : φ y = φ x := by simp [y, hφm]
  refine ⟨y, hφy, le_antisymm ?_ ?_⟩
  · have h1 : star y * y = cfcₙ (fun t ↦ t * (1 + g t) ^ 2) h := by
      have h2 : star y * y = h + h * m + m * h + m * h * m := by
        simp only [y, h, star_add, star_mul, hm]
        noncomm_ring
      have h3 : (fun t : ℝ ↦ t * (1 + g t) ^ 2) =
          fun t ↦ t + t * g t + g t * t + g t * t * g t := by
        funext t; ring
      rw [h2, h3, cfcₙ_add (fun t ↦ t + t * g t + g t * t) (fun t ↦ g t * t * g t) h,
        cfcₙ_add (fun t ↦ t + t * g t) (fun t ↦ g t * t) h,
        cfcₙ_add (fun t ↦ t) (fun t ↦ t * g t) h, cfcₙ_mul (fun t ↦ t) g h,
        cfcₙ_mul (fun t ↦ g t * t) g h, cfcₙ_mul g (fun t ↦ t) h, cfcₙ_id' ℝ h]
    have h4 : ‖y‖ * ‖y‖ ≤ r ^ 2 := by
      rw [← CStarRing.norm_star_mul_self, h1]
      refine norm_cfcₙ_le fun t ht ↦ ?_
      let _ := CStarAlgebra.spectralOrder A
      have := CStarAlgebra.spectralOrderedRing A
      have h5 : 0 ≤ t := quasispectrum_nonneg_of_nonneg h (star_mul_self_nonneg x) t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_one_add_liftCutoff_sq_le hr
    nlinarith [norm_nonneg y]
  · rw [hrdef, ← hφy]
    exact NonUnitalStarAlgHom.norm_apply_le φ y

/-- [The range of a \*-homomorphism between C\*-algebras](hyp:φ) [is closed](goal). -/
theorem isClosed_range_starHom (φ : A →⋆ₙₐ[ℂ] B) : IsClosed (Set.range φ) := by
  let f : NormedAddGroupHom A B :=
    { toFun := φ
      map_add' := map_add φ
      bound' := ⟨1, fun a ↦ by simpa using NonUnitalStarAlgHom.norm_apply_le φ a⟩ }
  have h1 : f.SurjectiveOnWith f.range 1 := by
    rintro _ ⟨a, rfl⟩
    obtain ⟨y, hy, hn⟩ := exists_apply_eq_norm_eq φ a
    exact ⟨y, hy, by rw [one_mul]; exact hn.le⟩
  have h2 := controlled_closure_of_complete (one_pos) (one_pos) h1
  rw [← closure_subset_iff_isClosed]
  intro b hb
  obtain ⟨a, ha, -⟩ := h2 b hb
  exact ⟨a, ha⟩

end Toolkit.Foundations.Operator
