module

public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.CyclicStateRepresentation
public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.QuasiStatePositivity
public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.UnitalStatePositivity

/-!
# Extension of functionals to states, and the elements at which a state is one

A linear functional on a vector space which is bounded by the norm of a linear map T into a unital
C*-algebra extends to a state of that algebra, if it is one at an element which T maps to a
projection. If a quasi-state is one at an element v of norm at most one, then it is invariant under
conjugation by v. -/

@[expose] public section

namespace Toolkit.Tricks.Analysis.Normed

universe u v

/-- **Extension of functionals**: a linear functional ψ with [|ψ(x)| ≤ ‖T x‖](hyp:h) for a linear
map T into a normed space [is the composition of T with a functional of norm at most one](goal). -/
theorem exists_dual_comp_eq {V : Type v} [AddCommGroup V] [Module ℂ V] {W : Type u}
    [NormedAddCommGroup W] [NormedSpace ℂ W] (T : V →ₗ[ℂ] W) (ψ : V →ₗ[ℂ] ℂ)
    (h : ∀ x, ‖ψ x‖ ≤ ‖T x‖) : ∃ f : W →L[ℂ] ℂ, ‖f‖ ≤ 1 ∧ ∀ x, f (T x) = ψ x := by
  obtain ⟨g, hg⟩ := T.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_rangeRestrict T)
  have hg' (w : LinearMap.range T) : T (g w) = w := by
    have h1 := congrArg (fun F ↦ ((F w : LinearMap.range T) : W)) hg
    exact h1
  let f₀ : LinearMap.range T →L[ℂ] ℂ := (ψ.comp g).mkContinuous 1 fun w ↦ by
    rw [one_mul]
    refine (h (g w)).trans_eq ?_
    rw [hg']
    rfl
  obtain ⟨f, hf, hfn⟩ := exists_extension_norm_eq (LinearMap.range T) f₀
  refine ⟨f, hfn.trans_le (LinearMap.mkContinuous_norm_le _ zero_le_one _), fun x ↦ ?_⟩
  have h1 : f (T x) = ψ (g ⟨T x, x, rfl⟩) := hf ⟨T x, x, rfl⟩
  have h2 := h (g ⟨T x, x, rfl⟩ - x)
  rw [map_sub, map_sub, hg', sub_self, norm_zero] at h2
  rw [h1]
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h2)

/-- **Extension to a state**: a linear functional ψ with [|ψ(x)| ≤ ‖T x‖](hyp:h) for a linear map T
into a unital C*-algebra [is the composition of T with a state](goal), if [ψ is one at an element
which T maps to a projection e](hyp:he,he1,h1), and [e is a unit for the range of T](hyp:heT). -/
theorem exists_state_comp_eq {V : Type v} [AddCommGroup V] [Module ℂ V] {B : Type u}
    [CStarAlgebra B] (T : V →ₗ[ℂ] B) (ψ : V →ₗ[ℂ] ℂ) (h : ∀ x, ‖ψ x‖ ≤ ‖T x‖) {e : V}
    (he : star (T e) * T e = T e) (heT : ∀ x, T e * T x * T e = T x) (h1 : ψ e = 1) :
    ∃ f ∈ quasiStateSpace B, ∀ x, f (T x) = ψ x := by
  obtain ⟨g, hgn, hg⟩ := exists_dual_comp_eq T ψ h
  have hen : ‖T e‖ ≤ 1 := by
    have h2 := CStarRing.norm_star_mul_self (x := T e)
    rw [he] at h2
    by_contra! h3
    nlinarith
  let f : B →L[ℂ] ℂ := g.comp ((ContinuousLinearMap.mul ℂ B (T e)).comp
    ((ContinuousLinearMap.mul ℂ B).flip (T e)))
  have hf (b : B) : f b = g (T e * (b * T e)) := rfl
  have hee : T e * T e = T e := by
    have h2 : star (T e) = T e := by
      conv_lhs => rw [← he]
      rw [star_mul, star_star, he]
    rw [h2] at he
    exact he
  refine ⟨StrongDual.toWeakDual f, quasiState_mem_of_norm_le_one_apply_one_eq_one _ ?_ ?_,
    fun x ↦ ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun b ↦ ?_
    change ‖f b‖ ≤ 1 * ‖b‖
    rw [hf, one_mul]
    calc ‖g (T e * (b * T e))‖ ≤ 1 * ‖T e * (b * T e)‖ := g.le_of_opNorm_le hgn _
      _ ≤ 1 * (1 * (‖b‖ * 1)) := by
          gcongr
          exact (norm_mul_le _ _).trans (mul_le_mul hen ((norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_left hen (norm_nonneg _))) (norm_nonneg _) zero_le_one)
      _ = ‖b‖ := by ring
  · change f 1 = 1
    rw [hf, one_mul, hee, hg, h1]
  · change f (T x) = ψ x
    rw [hf, ← mul_assoc, heT, hg]

/-- **Invariance of states**: let [f be a quasi-state](hyp:hf) and [v an element of norm at most
one](hyp:hv) with [f(v) = 1](hyp:h1). Then [f is invariant under conjugation by v](goal). -/
theorem quasiState_conj_eq {B : Type u} [NonUnitalCStarAlgebra B] {f : WeakDual ℂ B}
    (hf : f ∈ quasiStateSpace B) {v : B} (hv : ‖v‖ ≤ 1) (h1 : f v = 1) (x : B) :
    f (v * x * star v) = f x := by
  obtain ⟨L, Ω, hΩn, hΩ, -⟩ := exists_cyclicRepresentation_of_quasiState f hf
  have hΩ1 : ‖Ω‖ ^ 2 ≤ 1 := hΩn.trans_le hf.2
  -- The vector is fixed by the elements at which the state is one.
  have hfix (w : B) (hw : ‖w‖ ≤ 1) (hfw : f w = 1) : L.hom w Ω = Ω := by
    have h2 : ‖L.hom w Ω‖ ≤ ‖Ω‖ := by
      refine ((L.hom w).le_opNorm Ω).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
      exact (NonUnitalStarAlgHom.norm_apply_le L.hom w).trans hw
    have h3 : ‖Ω - L.hom w Ω‖ ^ 2 ≤ 0 := by
      rw [@norm_sub_sq ℂ, hΩ, hfw]
      have h4 : ‖L.hom w Ω‖ ^ 2 ≤ ‖Ω‖ ^ 2 := by gcongr
      simp only [RCLike.one_re]
      linarith
    have h5 : ‖Ω - L.hom w Ω‖ = 0 := by
      have := sq_nonneg ‖Ω - L.hom w Ω‖
      exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h3 this)
    exact (sub_eq_zero.mp (norm_eq_zero.mp h5)).symm
  have h2 : f (star v) = 1 := by
    rw [quasiState_apply_star f hf, h1]
    simp
  have h3 := hfix (star v) (by rwa [norm_star]) h2
  have h4 : L.hom (v * x * star v) Ω = L.hom v (L.hom x Ω) := by
    rw [map_mul, map_mul]
    change L.hom v (L.hom x (L.hom (star v) Ω)) = _
    rw [h3]
  rw [← hΩ, h4, ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
    ← map_star, h3, hΩ]

end Toolkit.Tricks.Analysis.Normed
