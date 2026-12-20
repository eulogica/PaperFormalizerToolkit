module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.QuasiStateBasic

/-!
# Pullback of quasi-states along C*-algebra homomorphisms

Star algebra homomorphisms are contractive. Precomposition therefore preserves
both positivity on adjoint squares and the norm bound defining quasi-states.
-/

@[expose] public section

universe u v

namespace Toolkit.Tricks.Analysis.Normed

open scoped CStarAlgebra

variable {A : Type u} {B : Type v}
  [hA : NonUnitalCStarAlgebra A] [hB : NonUnitalCStarAlgebra B]

/-- For [a complex star algebra homomorphism between C*-algebras](hyp:A,B,hA,hB,φ)
and [a continuous complex linear functional on its target](hyp:f), the
[pullback functional](goal) is their composition. -/
noncomputable def quasiStatePullback (φ : A →⋆ₙₐ[ℂ] B) (f : WeakDual ℂ B) : WeakDual ℂ A :=
  f.toStrongDual.comp
    ({ toFun := φ
       map_add' := map_add φ
       map_smul' := map_smul φ
       cont := map_continuous φ } : A →L[ℂ] B)

/-- For [a complex star algebra homomorphism between C*-algebras](hyp:A,B,hA,hB,φ),
[a quasi-state on its target](hyp:f,hf) [pulls back to a quasi-state on its source](goal). -/
theorem quasiStatePullback_mem (φ : A →⋆ₙₐ[ℂ] B) (f : WeakDual ℂ B)
    (hf : f ∈ quasiStateSpace B) : quasiStatePullback φ f ∈ quasiStateSpace A := by
  constructor
  · intro a
    change 0 ≤ (f (φ (star a * a))).re ∧ (f (φ (star a * a))).im = 0
    simpa only [map_mul, map_star] using hf.1 (φ a)
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro a
    change ‖f (φ a)‖ ≤ 1 * ‖a‖
    calc
      _ ≤ ‖f.toStrongDual‖ * ‖φ a‖ := f.toStrongDual.le_opNorm (φ a)
      _ ≤ 1 * ‖a‖ := mul_le_mul hf.2 (NonUnitalStarAlgHom.norm_apply_le φ a)
        (norm_nonneg _) zero_le_one

end Toolkit.Tricks.Analysis.Normed
