module

public import Mathlib.Analysis.Convex.KreinMilman
public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.QuasiStateTopology

/-! Private analytic bridge prototype. No live installation or release claim. -/

public section

universe u

namespace Toolkit.Tricks.Analysis.Normed

set_option diagnostics true in
theorem exists_isPureState_detecting {A : Type u} [NonUnitalCStarAlgebra A]
    (b : A) (F : WeakDual ℂ A) (hF : F ∈ quasiStateSpace A) (hFb : F b ≠ 0) :
    ∃ f : WeakDual ℂ A, IsPureState f ∧ f b ≠ 0 := by
  classical
  let : IsScalarTower ℝ ℂ (WeakDual ℂ A) :=
    inferInstanceAs (IsScalarTower ℝ ℂ (A →L[ℂ] ℂ))
  let : LocallyConvexSpace ℝ (WeakDual ℂ A) :=
    (WeakDual.withSeminorms ℂ A).toLocallyConvexSpace
  by_contra! hnone
  have hext : (quasiStateSpace A).extremePoints ℝ ⊆ {f : WeakDual ℂ A | f b = 0} := by
    intro f hf
    by_cases hz : f = 0
    · subst f
      rfl
    · exact hnone f ⟨hz, hf⟩
  have hconvex : Convex ℝ {f : WeakDual ℂ A | f b = 0} := by
    intro f hf g hg r s _ _ _
    change f b = 0 at hf
    change g b = 0 at hg
    change r • f b + s • g b = 0
    simp only [hf, hg, smul_zero, add_zero]
  have hclosed : IsClosed {f : WeakDual ℂ A | f b = 0} :=
    isClosed_eq (WeakDual.eval_continuous b) continuous_const
  have hhull : convexHull ℝ ((quasiStateSpace A).extremePoints ℝ) ⊆
      {f : WeakDual ℂ A | f b = 0} := convexHull_min hext hconvex
  have hsub : closure (convexHull ℝ ((quasiStateSpace A).extremePoints ℝ)) ⊆
      {f : WeakDual ℂ A | f b = 0} := closure_minimal hhull hclosed
  have hclosure : closure (convexHull ℝ ((quasiStateSpace A).extremePoints ℝ)) =
      quasiStateSpace A := closure_convexHull_extremePoints
    (isCompact_quasiStateSpace (A := A)) (convex_quasiStateSpace (A := A))
  rw [hclosure] at hsub
  exact hFb (hsub hF)

theorem smul_mem_quasiStateSpace_of_nonneg_le_one {A : Type u} [NonUnitalCStarAlgebra A]
    (f : WeakDual ℂ A) (hf : f ∈ quasiStateSpace A)
    (r : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1) : r • f ∈ quasiStateSpace A := by
  constructor
  · intro a
    change 0 ≤ (r • f (star a * a)).re ∧ (r • f (star a * a)).im = 0
    constructor
    · simpa only [Complex.smul_re, smul_eq_mul] using mul_nonneg hr (hf.1 a).1
    · simp only [Complex.smul_im, smul_eq_mul, (hf.1 a).2, mul_zero]
  · change ‖r • f.toStrongDual‖ ≤ 1
    rw [norm_smul, Real.norm_of_nonneg hr]
    exact (mul_le_mul_of_nonneg_left hf.2 hr).trans (by simpa using hr1)


end Toolkit.Tricks.Analysis.Normed
