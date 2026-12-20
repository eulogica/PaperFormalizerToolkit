module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.Notation.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Order.Ring.Unbundled.Basic
public import Mathlib.Algebra.Order.Star.Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Ring.Nat
public import Mathlib.Algebra.Star.Basic
public import Mathlib.Algebra.Star.SelfAdjoint
public import Mathlib.Analysis.CStarAlgebra.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.CStarAlgebra.GelfandDuality
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Data.Int.Cast.Defs
public import Mathlib.Data.Nat.Cast.Defs
public import Mathlib.Data.Nat.Init
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Real.Star
public import Mathlib.Order.Defs.LinearOrder
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Lattice
public import Mathlib.Tactic.Linarith.Lemmas
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Result
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Ring.Common

/-!
# Toolkit.Foundations.Operator.CStarAlgebraBasics

Elementary norm identities in C*-algebras not yet in Mathlib, such as norms of sums of mutually orthogonal elements.
-/

public section

namespace Toolkit.Foundations.Operator

section

open scoped Topology ENNReal CStarAlgebra
universe u v
variable {A : Type u} [NonUnitalCStarAlgebra A]

/-- If [the adjoint of the first element times the second is zero](hyp:hab) and
[the first element times the adjoint of the second is zero](hyp:habstar), then
[the norm of their sum is the larger of their two norms](goal). -/
theorem norm_add_eq_max_of_star_mul_eq_zero (a b : A)
    (hab : star a * b = 0) (habstar : a * star b = 0) :
    ‖a + b‖ = max ‖a‖ ‖b‖ := by
  have hba : star b * a = 0 := by
    simpa only [star_mul, star_star, star_zero] using congrArg star hab
  have hexpand : star (a + b) * (a + b) = star a * a + star b * b := by
    simp only [star_add, add_mul, mul_add, hab, hba, add_zero, zero_add]
  have hprod : (star a * a) * (star b * b) = 0 := by
    calc
      (star a * a) * (star b * b) = star a * (a * star b) * b := by
        simp only [mul_assoc]
      _ = 0 := by rw [habstar, mul_zero, zero_mul]
  have hself := (IsSelfAdjoint.star_mul_self a).norm_add_eq_max
    (IsSelfAdjoint.star_mul_self b) hprod
  have hsq : ‖a + b‖ * ‖a + b‖ = max (‖a‖ * ‖a‖) (‖b‖ * ‖b‖) := by
    rw [← CStarRing.norm_star_mul_self, hexpand, hself,
      CStarRing.norm_star_mul_self, CStarRing.norm_star_mul_self]
  by_cases hn : ‖a‖ ≤ ‖b‖
  · have hs : ‖a‖ * ‖a‖ ≤ ‖b‖ * ‖b‖ := by nlinarith [norm_nonneg a]
    rw [max_eq_right hn]
    rw [max_eq_right hs] at hsq
    nlinarith [norm_nonneg (a + b), norm_nonneg b]
  · have hn' : ‖b‖ ≤ ‖a‖ := le_of_not_ge hn
    have hs : ‖b‖ * ‖b‖ ≤ ‖a‖ * ‖a‖ := by nlinarith [norm_nonneg b]
    rw [max_eq_left hn']
    rw [max_eq_left hs] at hsq
    nlinarith [norm_nonneg (a + b), norm_nonneg a]

end

end Toolkit.Foundations.Operator
