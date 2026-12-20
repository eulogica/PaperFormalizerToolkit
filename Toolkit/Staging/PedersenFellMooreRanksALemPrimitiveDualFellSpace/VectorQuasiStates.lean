module

public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.CyclicStateRepresentation

/-!
# Normalized vector functionals

A positive upper bound for the squared norm of a vector normalizes its vector functional
to a quasi-state. No identity element is needed.
-/

public section

universe u

namespace Toolkit.Tricks.Analysis.Normed

/-- In [a Hilbert-space representation of a complex C*-algebra](hyp:A,hA,π), given
[a vector](hyp:w) and [a positive real number bounding its squared norm](hyp:r,hr,hw),
[there is a quasi-state whose product with that number is the vector functional](goal). -/
theorem HilbertRepresentation.exists_vectorQuasiState {A : Type u}
    [hA : NonUnitalCStarAlgebra A] (π : HilbertRepresentation A) (w : π.H)
    (r : ℝ) (hr : 0 < r) (hw : ‖w‖ ^ 2 ≤ r) :
    ∃ g ∈ quasiStateSpace A, ∀ a : A, r • g a = inner ℂ w (π.hom a w) := by
  let l : A →ₗ[ℂ] ℂ :=
    { toFun := fun a ↦ inner ℂ w (π.hom a w)
      map_add' := by intro a b; simp [inner_add_right]
      map_smul' := by intro c a; simp [inner_smul_right] }
  have hb (a : A) : ‖l a‖ ≤ ‖w‖ ^ 2 * ‖a‖ := by
    calc
      _ ≤ ‖w‖ * ‖π.hom a w‖ := norm_inner_le_norm _ _
      _ ≤ ‖w‖ * (‖π.hom a‖ * ‖w‖) := by
        gcongr
        exact (π.hom a).le_opNorm w
      _ ≤ ‖w‖ * (‖a‖ * ‖w‖) := by
        gcongr
        exact NonUnitalStarAlgHom.norm_apply_le π.hom a
      _ = ‖w‖ ^ 2 * ‖a‖ := by ring
  let F := l.mkContinuous (‖w‖ ^ 2) hb
  let g : WeakDual ℂ A := StrongDual.toWeakDual (r⁻¹ • F)
  have heval (a : A) : g a = r⁻¹ • inner ℂ w (π.hom a w) := rfl
  refine ⟨g, ⟨?_, ?_⟩, ?_⟩
  · intro a
    have he : inner ℂ w (π.hom (star a * a) w) =
        inner ℂ (π.hom a w) (π.hom a w) := by
      rw [← (π.hom a).adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        ← map_star, map_mul]
      rfl
    rw [heval, he]
    constructor
    · simpa using mul_nonneg (inv_nonneg.mpr hr.le)
        (inner_self_nonneg (𝕜 := ℂ) (x := π.hom a w))
    · have hi : (inner ℂ (π.hom a w) (π.hom a w)).im = 0 :=
        inner_self_im (𝕜 := ℂ) _
      rw [Complex.smul_im, hi, smul_zero]
  · change ‖r⁻¹ • F‖ ≤ 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    calc
      r⁻¹ * ‖F‖ ≤ r⁻¹ * ‖w‖ ^ 2 := by
        gcongr
        exact l.mkContinuous_norm_le (sq_nonneg _) hb
      _ ≤ r⁻¹ * r := mul_le_mul_of_nonneg_left hw (le_of_lt (inv_pos.mpr hr))
      _ = 1 := inv_mul_cancel₀ hr.ne'
  · intro a
    rw [heval, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]

end Toolkit.Tricks.Analysis.Normed
