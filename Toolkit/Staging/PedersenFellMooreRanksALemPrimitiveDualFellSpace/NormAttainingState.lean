module

public import Mathlib.Analysis.CStarAlgebra.Unitization
public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.QuasiStatePullback
public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.SpectralNormAttainment

/-!
# Norm-attaining quasi-states without an identity assumption

Apply the unital spectral construction in the canonical unitization and restrict
the resulting state. The unitization inclusion is isometric, so the squared norm
is unchanged. This module has no ideal annihilation obligation.
-/

public section

universe u

namespace Toolkit.Tricks.Analysis.Normed

/-- For [an element of a complex C*-algebra, which may lack an identity](hyp:A,hA,a),
[there is a quasi-state taking its adjoint square to the squared norm of the element](goal). -/
theorem exists_quasiState_apply_star_mul_self_eq_sq_norm {A : Type u}
    [hA : NonUnitalCStarAlgebra A] (a : A) :
    ∃ f : WeakDual ℂ A, f ∈ quasiStateSpace A ∧ f (star a * a) = (‖a‖ ^ 2 : ℂ) := by
  obtain ⟨f, hf, ha⟩ := exists_quasiState_apply_star_mul_self_eq_sq_norm_unital
    (a : Unitization ℂ A)
  let φ := Unitization.inrNonUnitalStarAlgHom ℂ A
  refine ⟨quasiStatePullback φ f, quasiStatePullback_mem φ f hf, ?_⟩
  change f (φ (star a * a)) = _
  simpa only [map_mul, map_star, Unitization.norm_inr] using! ha

end Toolkit.Tricks.Analysis.Normed
