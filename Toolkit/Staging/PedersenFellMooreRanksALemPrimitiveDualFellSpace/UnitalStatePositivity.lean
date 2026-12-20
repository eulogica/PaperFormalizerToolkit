module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Module
public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.QuasiStateBasic

/-!
# Positivity of contractive functionals taking value one at the identity

This unital auxiliary result is a step toward positive Hahn-Banach extension. The main
primitive-spectrum theorem still concerns possibly nonunital algebras; unitization can
be used internally, without imposing a unit on that theorem.
-/

public section

universe u

namespace Toolkit.Tricks.Analysis.Normed

/-- On [a unital complex C*-algebra](hyp:B,hB), a [continuous complex linear
functional](hyp:f) [of norm at most one](hyp:hnorm) [taking value one at the identity](hyp:hone)
[is a quasi-state](goal).

One route proves reality on self-adjoint elements using the C*-norm of one plus an
imaginary scalar multiple of such an element. For a positive contraction b, the
inequality for one minus b then forces the value at b to be nonnegative. Apply this
to normalized adjoint squares. Neither an order instance nor positivity is assumed.
-/
theorem quasiState_mem_of_norm_le_one_apply_one_eq_one {B : Type u}
    [hB : CStarAlgebra B] (f : WeakDual ℂ B)
    (hnorm : ‖f.toStrongDual‖ ≤ 1) (hone : f 1 = 1) :
    f ∈ quasiStateSpace B := by
  have : Nontrivial B := ⟨⟨1, 0, fun h ↦ by simp [h] at hone⟩⟩
  have hf (x : B) : ‖f x‖ ≤ ‖x‖ :=
    (f.toStrongDual.le_opNorm x).trans (by nlinarith [norm_nonneg x])
  -- The C*-identity bounds the square of the norm with no linear term in t.
  -- Contractivity then forces the imaginary part on self-adjoint elements to vanish.
  have hreal (a : B) (ha : IsSelfAdjoint a) : (f a).im = 0 := by
    have hbound (t : ℝ) :
        (t - (f a).im) ^ 2 + (f a).re ^ 2 ≤ t ^ 2 + ‖a‖ ^ 2 := by
      have hid : star (t • (1 : B) + Complex.I • a) *
          (t • (1 : B) + Complex.I • a) = (t ^ 2) • (1 : B) + a * a := by
        simp [star_add, star_smul, ha.star_eq, add_mul, mul_add,
          smul_smul, Complex.I_mul_I]
        module
      have hb : ‖t • (1 : B) + Complex.I • a‖ ^ 2 ≤ t ^ 2 + ‖a‖ ^ 2 := by
        calc
          _ = ‖star (t • (1 : B) + Complex.I • a) *
              (t • (1 : B) + Complex.I • a)‖ := by
                rw [CStarRing.norm_star_mul_self, pow_two]
          _ ≤ ‖(t ^ 2) • (1 : B)‖ + ‖a * a‖ := by rw [hid]; exact norm_add_le _ _
          _ = _ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t),
            norm_one, mul_one, ha.norm_mul_self]
      have hb' := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2
        (hf (t • (1 : B) + Complex.I • a))
      have heval : f (t • (1 : B) + Complex.I • a) = (t : ℂ) + Complex.I * f a := by
        simp [map_add, ← Complex.coe_smul, hone]
      rw [heval, Complex.sq_norm, Complex.normSq_apply] at hb'
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        zero_mul, Complex.I_im, one_mul, zero_sub, Complex.add_im, Complex.ofReal_im,
        Complex.mul_im, zero_add] at hb'
      nlinarith
    by_contra hi
    have ht := hbound (-((‖a‖ ^ 2 + 1) / (2 * (f a).im)))
    have ht' : 2 * (-((‖a‖ ^ 2 + 1) / (2 * (f a).im))) * (f a).im =
        -(‖a‖ ^ 2 + 1) := by field_simp [hi]
    nlinarith [sq_nonneg (f a).re, sq_nonneg (f a).im]
  let _ := CStarAlgebra.spectralOrder B
  let _ := CStarAlgebra.spectralOrderedRing B
  refine ⟨?_, hnorm⟩
  intro a
  have hb : 0 ≤ star a * a := star_mul_self_nonneg a
  have hsa := IsSelfAdjoint.star_mul_self a
  refine ⟨?_, hreal _ hsa⟩
  -- For positive b, the interval estimate gives ‖‖b‖ • 1 - b‖ ≤ ‖b‖.
  -- Applying f and taking real parts proves nonnegativity without dividing by ‖b‖.
  let r : ℝ := ‖star a * a‖
  have hle : star a * a ≤ algebraMap ℝ B r := hsa.le_algebraMap_norm_self
  have hp : 0 ≤ algebraMap ℝ B r - star a * a := sub_nonneg.mpr hle
  have hn : ‖algebraMap ℝ B r - star a * a‖ ≤ r := by
    apply (CStarAlgebra.norm_le_iff_le_algebraMap _ (norm_nonneg _) hp).2
    exact sub_le_self _ hb
  have hv := (Complex.re_le_norm (f (algebraMap ℝ B r - star a * a))).trans
    ((hf _).trans hn)
  have heval : f (algebraMap ℝ B r - star a * a) = (r : ℂ) - f (star a * a) := by
    rw [map_sub, Algebra.algebraMap_eq_smul_one]
    simp [← Complex.coe_smul, hone]
  rw [heval, Complex.sub_re, Complex.ofReal_re] at hv
  linarith

end Toolkit.Tricks.Analysis.Normed
