module

public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.QuasiStateBasic

/-!
# Contractive bounds for quasi-states

These elementary bounds separate operator-norm estimates from positivity and ideal
annihilation. They apply to nonunital complex C*-algebras and require no order instance.
The stronger distance estimate in IdealQuasiStateBounds must additionally use annihilation;
these bounds alone do not establish that estimate or existence of norm-attaining states.
-/

public section

universe u

namespace Toolkit.Tricks.Analysis.Normed

variable {A : Type u} [hA : NonUnitalCStarAlgebra A]

/-- For [a quasi-state on a complex C*-algebra](hyp:A,hA,f,hf) and [an algebra
element](hyp:a), [the absolute value of the functional's value is bounded by the
element's norm](goal). -/
theorem norm_quasiState_apply_le (f : WeakDual ℂ A) (hf : f ∈ quasiStateSpace A) (a : A) :
    ‖f a‖ ≤ ‖a‖ := by
  calc
    ‖f a‖ ≤ ‖f.toStrongDual‖ * ‖a‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖a‖ := mul_le_mul_of_nonneg_right hf.2 (norm_nonneg a)
    _ = ‖a‖ := one_mul _

/-- For [a quasi-state on a complex C*-algebra](hyp:A,hA,f,hf) and [an algebra
element](hyp:a), [the real value on its adjoint square is bounded by the square
of its norm](goal). -/
theorem quasiState_star_mul_self_re_le_norm_sq
    (f : WeakDual ℂ A) (hf : f ∈ quasiStateSpace A) (a : A) :
    (f (star a * a)).re ≤ ‖a‖ ^ 2 := by
  calc
    (f (star a * a)).re ≤ ‖f (star a * a)‖ := Complex.re_le_norm _
    _ ≤ ‖star a * a‖ := norm_quasiState_apply_le f hf _
    _ = ‖a‖ ^ 2 := by rw [CStarRing.norm_star_mul_self, pow_two]

end Toolkit.Tricks.Analysis.Normed
