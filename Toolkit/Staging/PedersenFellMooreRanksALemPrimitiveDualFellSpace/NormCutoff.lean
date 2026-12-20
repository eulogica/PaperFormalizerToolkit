module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique

/-!
# Functional-calculus cutoffs detect norm superlevels

The scalar function vanishes at zero, so this construction works without a unit.
This layer has no representations or primitive spectra and can be checked independently
of the representation quotient-norm estimate.
-/

@[expose] public section

universe u

namespace Toolkit.Tricks.Analysis.Normed

variable {A : Type u} [hA : NonUnitalCStarAlgebra A]

/-- For [an element of a complex C*-algebra](hyp:A,hA,a) and [a real threshold](hyp:r),
the [norm cutoff](goal) is the positive part above the squared threshold, applied by
continuous functional calculus to the element's adjoint times itself. -/
noncomputable def normCutoff (a : A) (r : ℝ) : A :=
  cfcₙ (fun t : ℝ ↦ max (t - r ^ 2) 0) (star a * a)

/-- For [an element of a complex C*-algebra](hyp:A,hA,a) and
[a nonnegative real threshold](hyp:r,hr), [the norm cutoff is nonzero exactly when
the element's norm exceeds that threshold](goal).

Use cfcₙ_eq_cfcₙ_iff_eqOn with the zero scalar function. The positive element
star a * a has nonnegative real quasispectrum whose greatest point is its norm;
CStarRing.norm_star_mul_self identifies this endpoint with ‖a‖². The cutoff is
nonzero exactly when this endpoint exceeds r². This argument needs neither
primitive ideals nor a quotient C*-algebra.
-/
theorem normCutoff_ne_zero_iff (a : A) (r : ℝ) (hr : 0 ≤ r) :
    normCutoff a r ≠ 0 ↔ r < ‖a‖ := by
  let _ := CStarAlgebra.spectralOrder A
  have := CStarAlgebra.spectralOrderedRing A
  have ha : IsSelfAdjoint (star a * a) := .star_mul_self a
  have hpos : 0 ≤ star a * a := star_mul_self_nonneg a
  have hf : Continuous (fun t : ℝ ↦ max (t - r ^ 2) 0) := by fun_prop
  have hf0 : max (0 - r ^ 2) 0 = 0 := by
    simp [max_eq_right (neg_nonpos.mpr (sq_nonneg r))]
  have hz : normCutoff a r = 0 ↔ ‖a‖ ≤ r := by
    rw [normCutoff, ← cfcₙ_const_zero (R := ℝ) (a := star a * a),
      cfcₙ_eq_cfcₙ_iff_eqOn ha hf.continuousOn hf0]
    constructor
    · intro h
      obtain ⟨x, hx, hnorm⟩ :=
        (NonUnitalIsometricContinuousFunctionalCalculus.isGreatest_norm_quasispectrum
          (𝕜 := ℝ) (star a * a) ha).1
      have hxpos : 0 ≤ x := quasispectrum_nonneg_of_nonneg _ hpos _ hx
      have hxval : x = ‖a‖ ^ 2 := by
        simpa [Real.norm_eq_abs, abs_of_nonneg hxpos,
          CStarRing.norm_star_mul_self, pow_two] using hnorm
      have hmax := h hx
      dsimp at hmax
      have hle : x - r ^ 2 ≤ 0 := le_trans (le_max_left _ _) (le_of_eq hmax)
      rw [hxval] at hle
      nlinarith [norm_nonneg a]
    · intro h x hx
      have hbound :=
        NonUnitalIsometricContinuousFunctionalCalculus.norm_quasispectrum_le
          (𝕜 := ℝ) (star a * a) hx ha
      have hxle : x ≤ ‖a‖ ^ 2 := by
        calc
          x ≤ ‖x‖ := le_abs_self x
          _ ≤ ‖star a * a‖ := hbound
          _ = ‖a‖ ^ 2 := by rw [CStarRing.norm_star_mul_self, pow_two]
      dsimp
      apply max_eq_right
      nlinarith [norm_nonneg a]
  exact (not_congr hz).trans (not_le)

end Toolkit.Tricks.Analysis.Normed
