module

public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.CyclicStateRepresentation
public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.UnitalStatePositivity
public import Mathlib.Analysis.CStarAlgebra.Unitization
import Mathlib.Tactic.Ring

/-!
# Extending quasi-states to states of the minimal unitization

The GNS vector functional of the lifted representation has norm at most
the squared norm of its vector. The remaining mass is put on the scalar
character, so the extension is contractive and takes the value one at
the identity.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Toolkit.Tricks.Analysis.Normed

universe u

/-- Every quasi-state extends to a quasi-state of the unitization taking
the value one at the identity, and restricts to the original functional. -/
theorem exists_unitization_quasiState_extension {A : Type u}
    [NonUnitalCStarAlgebra A] (f : WeakDual ℂ A) (hf : f ∈ quasiStateSpace A) :
    ∃ F : WeakDual ℂ (Unitization ℂ A), F ∈ quasiStateSpace (Unitization ℂ A) ∧
      F 1 = 1 ∧ ∀ a : A, F (Unitization.inr a) = f a := by
  obtain ⟨π, v, hvNorm, hvEval, _⟩ := exists_cyclicRepresentation_of_quasiState f hf
  let B := Unitization ℂ A
  let r : ℝ := ‖v‖ ^ 2
  have hr : r ≤ 1 := hvNorm.trans_le hf.2
  let lifted : B →⋆ₐ[ℂ] (π.H →L[ℂ] π.H) := Unitization.starLift π.hom
  have hLift (a : A) : lifted (Unitization.inr a) = π.hom a := by
    calc
      lifted (Unitization.inr a) = Unitization.starLift.symm lifted a :=
        (Unitization.starLift_symm_apply_apply lifted a).symm
      _ = π.hom a := DFunLike.congr_fun (Unitization.starLift.symm_apply_apply π.hom) a
  let vector : B →ₗ[ℂ] ℂ :=
    { toFun := fun b => inner ℂ v (lifted b v)
      map_add' := by intro b c; simp [inner_add_right]
      map_smul' := by intro z b; simp [inner_smul_right] }
  let character : B →ₗ[ℂ] ℂ := (Unitization.fstHom ℂ A).toLinearMap
  let linear : B →ₗ[ℂ] ℂ := vector + ((1 - r : ℝ) : ℂ) • character
  have hOperator (b : B) : ‖lifted b‖ ≤ ‖b‖ := by
    simpa only [StarAlgHom.coe_toNonUnitalStarAlgHom] using
      NonUnitalStarAlgHom.norm_apply_le lifted.toNonUnitalStarAlgHom b
  have hVector (b : B) : ‖inner ℂ v (lifted b v)‖ ≤ r * ‖b‖ := by
    calc
      _ ≤ ‖v‖ * ‖lifted b v‖ := norm_inner_le_norm _ _
      _ ≤ ‖v‖ * (‖lifted b‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left ((lifted b).le_opNorm v) (norm_nonneg v)
      _ ≤ ‖v‖ * (‖b‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hOperator b) (norm_nonneg v)) (norm_nonneg v)
      _ = r * ‖b‖ := by dsimp [r]; ring
  have hScalar (b : B) : ‖b.fst‖ ≤ ‖b‖ := by
    rw [Unitization.norm_eq_sup]
    exact le_sup_left
  have hLinear (b : B) : ‖linear b‖ ≤ 1 * ‖b‖ := by
    change ‖inner ℂ v (lifted b v) + ((1 - r : ℝ) : ℂ) * b.fst‖ ≤ 1 * ‖b‖
    have hCoeff : ‖((1 - r : ℝ) : ℂ)‖ = 1 - r := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hr)]
    calc
      _ ≤ ‖inner ℂ v (lifted b v)‖ + ‖((1 - r : ℝ) : ℂ) * b.fst‖ := norm_add_le _ _
      _ = ‖inner ℂ v (lifted b v)‖ + (1 - r) * ‖b.fst‖ := by rw [norm_mul, hCoeff]
      _ ≤ r * ‖b‖ + (1 - r) * ‖b‖ :=
        add_le_add (hVector b) (mul_le_mul_of_nonneg_left (hScalar b) (sub_nonneg.mpr hr))
      _ = 1 * ‖b‖ := by ring
  let F : WeakDual ℂ B := StrongDual.toWeakDual (linear.mkContinuous 1 hLinear)
  have hNorm : ‖F.toStrongDual‖ ≤ 1 := linear.mkContinuous_norm_le zero_le_one hLinear
  have hEval (b : B) :
      F b = inner ℂ v (lifted b v) + ((1 - r : ℝ) : ℂ) * b.fst := rfl
  have hSelf : inner ℂ v v = (r : ℂ) :=
    (inner_self_eq_norm_sq_to_K v).trans (Complex.ofReal_pow ‖v‖ 2).symm
  have hOne : F 1 = 1 := by
    rw [hEval, map_one, Unitization.fst_one, mul_one]
    change inner ℂ v v + ((1 - r : ℝ) : ℂ) = 1
    rw [hSelf, ← Complex.ofReal_add]
    simpa only [Complex.ofReal_one] using
      congrArg (fun t : ℝ => (t : ℂ)) (show r + (1 - r) = 1 by ring)
  refine ⟨F, quasiState_mem_of_norm_le_one_apply_one_eq_one F hNorm hOne, hOne, ?_⟩
  intro a
  have hFst : (Unitization.inr a : B).fst = 0 := rfl
  rw [hEval, hLift a, hFst, mul_zero, add_zero, hvEval]

end Papers.DixmierSpectra260926319v2.Certificate
