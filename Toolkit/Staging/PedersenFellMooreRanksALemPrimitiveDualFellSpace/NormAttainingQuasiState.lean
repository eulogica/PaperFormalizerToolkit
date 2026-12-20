module

public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.ClosedIdealClosure
public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.ClosedIdealQuotient
public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.NormAttainingState

/-!
# Positive norm-attaining functionals that annihilate an ideal

This is the Hahn-Banach existence input, before taking extreme points and before GNS.
The ideal can be algebraic: its norm closure has the same distance function.
-/

public section

universe u

namespace Toolkit.Tricks.Analysis.Normed

/-- In [a complex C*-algebra](hyp:A,hA), given [a two-sided ideal](hyp:I) and
[an algebra element](hyp:a), [there is a quasi-state
vanishing on the ideal whose value on the element's adjoint square equals the square
of that distance](goal).

The proof closes the ideal, passes to the C*-quotient, and pulls back a norm-attaining
quasi-state. It also applies when the distance is zero, and requires neither a unit
nor separability.
-/
theorem idealNormAttainingQuasiStates_nonempty {A : Type u}
    [hA : NonUnitalCStarAlgebra A] (I : TwoSidedIdeal A) (a : A) :
    (idealNormAttainingQuasiStates I a).Nonempty := by
  let J := twoSidedIdealNormClosure I
  have hJ : IsClosed (J : Set A) := by
    rw [show (J : Set A) = closure (I : Set A) from coe_twoSidedIdealNormClosure I]
    exact isClosed_closure
  let φ := closedIdealQuotientMap J hJ
  obtain ⟨f, hf, ha⟩ := exists_quasiState_apply_star_mul_self_eq_sq_norm (φ a)
  refine ⟨quasiStatePullback φ f, quasiStatePullback_mem φ f hf, ?_, ?_⟩
  · intro x hx
    have hxJ : x ∈ J := by
      change x ∈ (J : Set A)
      rw [show (J : Set A) = closure (I : Set A) from coe_twoSidedIdealNormClosure I]
      exact subset_closure hx
    have hφ : φ x = 0 := (Submodule.Quotient.mk_eq_zero (closedIdealSubmodule J hJ)).mpr hxJ
    change f (φ x) = 0
    rw [hφ, map_zero]
  · change f (φ (star a * a)) = _
    rw [map_mul, map_star, ha]
    have hn : ‖φ a‖ = Metric.infDist a (I : Set A) := by
      change ‖(Submodule.Quotient.mk a : ClosedIdealQuotient J hJ)‖ = _
      rw [norm_mk_closedIdealQuotient, show (J : Set A) = closure (I : Set A) from
        coe_twoSidedIdealNormClosure I, Metric.infDist_closure]
    rw [hn]

end Toolkit.Tricks.Analysis.Normed
