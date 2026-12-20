module

public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.QuasiStateBounds
public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.QuasiStatePositivity

/-!
# Quasi-state bounds and the face annihilating an ideal

These positivity arguments are independent of norm-attaining functional existence.
They are the two analytic inputs for extracting a pure norm-attaining state.
-/

public section

universe u

namespace Toolkit.Tricks.Analysis.Normed

variable {A : Type u} [hA : NonUnitalCStarAlgebra A]

/-- For [a two-sided ideal of a complex C*-algebra](hyp:A,hA,I), [an algebra
element](hyp:a), and [a quasi-state](hyp:f,hf) [vanishing on the ideal](hyp:hI),
[the real value on the element's adjoint square is at most its squared distance
from the ideal](goal).

Use the Cauchy-Schwarz inequality for positive functionals. For each ideal element b,
the value on the adjoint square of a equals that on the adjoint square of a-b;
contractivity then bounds it by the square of the norm of a-b. Take the infimum.
In particular, this does not require constructing a quotient C*-algebra.
-/
theorem quasiState_star_mul_self_le_infDist_sq (I : TwoSidedIdeal A) (a : A)
    (f : WeakDual ℂ A) (hf : f ∈ quasiStateSpace A) (hI : ∀ x ∈ I, f x = 0) :
    (f (star a * a)).re ≤ Metric.infDist a (I : Set A) ^ 2 := by
  have heq (b : A) (hb : b ∈ I) :
      f (star (a - b) * (a - b)) = f (star a * a) := by
    have hab : f (star a * b) = 0 := hI _ (I.mul_mem_left _ _ hb)
    have hbb : f (star b * b) = 0 := hI _ (I.mul_mem_left _ _ hb)
    have hba : f (star b * a) = 0 := by
      simpa [star_mul, hab] using quasiState_apply_star f hf (star a * b)
    simp [star_sub, mul_sub, sub_mul, map_sub, hab, hbb, hba]
  have hs : Real.sqrt (f (star a * a)).re ≤ Metric.infDist a (I : Set A) := by
    apply (Metric.le_infDist ⟨0, I.zero_mem⟩).2
    intro b hb
    have hbound := quasiState_star_mul_self_re_le_norm_sq f hf (a - b)
    rw [heq b hb] at hbound
    rw [dist_eq_norm]
    have hsq := Real.sq_sqrt (hf.1 a).1
    have hnonneg := Real.sqrt_nonneg (f (star a * a)).re
    have hn := norm_nonneg (a - b)
    nlinarith
  have hsq := Real.sq_sqrt (hf.1 a).1
  have hnonneg := Real.sqrt_nonneg (f (star a * a)).re
  nlinarith

/-- For [a two-sided ideal of a complex C*-algebra](hyp:A,hA,I), [the quasi-states
vanishing on that ideal form an extreme subset of the quasi-state space](goal).

If a strict convex combination vanishes on the ideal, positivity forces both
summands to vanish on every adjoint square of an ideal element. Cauchy-Schwarz
then forces both functionals to vanish on the whole ideal.
-/
theorem isExtreme_quasiStateSpace_annihilator (I : TwoSidedIdeal A) :
    IsExtreme ℝ (quasiStateSpace A) {f ∈ quasiStateSpace A | ∀ x ∈ I, f x = 0} := by
  refine ⟨fun _ h ↦ h.1, ?_⟩
  intro f hf g hg k hk hseg
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hseg
  refine ⟨hf, fun x hx ↦ ?_⟩
  apply quasiState_apply_eq_zero_of_square_eq_zero f hf
  have hz := hk.2 (star x * x) (I.mul_mem_left _ _ hx)
  have heq := congrArg Complex.re hz
  change (s • f (star x * x) + t • g (star x * x)).re = 0 at heq
  simp only [Complex.add_re, Complex.smul_re, smul_eq_mul] at heq
  have hf0 := (hf.1 x).1
  have hg0 := (hg.1 x).1
  have hre : (f (star x * x)).re = 0 := by nlinarith
  exact Complex.ext hre (hf.1 x).2

end Toolkit.Tricks.Analysis.Normed
