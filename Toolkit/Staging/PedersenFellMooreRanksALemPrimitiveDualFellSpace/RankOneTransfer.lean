module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.Representation

/-!
# Transferring a rank-one vector functional through a common kernel

An algebra element represented by a rank-one projection cuts out a scalar corner.
Equal kernels transfer all corner identities to a second representation. A unit vector
in the range of the resulting nonzero projection then has the same vector functional.
Neither representation is assumed irreducible in this elementary transfer step.
-/

public section

universe u

namespace Toolkit.Tricks.Analysis.Normed

/-- For [two Hilbert-space representations of a complex C*-algebra](hyp:A,hA,π,ρ)
[with equal kernels](hyp:hker), suppose [a unit vector in the first space](hyp:v,hv)
has [its rank-one projection represented by an algebra element](hyp:e,he).
Then [a unit vector in the second space gives the same vector functional on the
algebra](goal).

In the first representation, e is self-adjoint and idempotent modulo the kernel, and
e*a*e has image inner(v, π(a)v) times π(e). Transfer these polynomial identities to ρ
using equality of kernels. The operator ρ(e) is nonzero since π(e) is nonzero.
Normalize a nonzero vector in its range to obtain w; evaluate the transferred corner
identity at w and take its inner product with w. This argument requires no claim
that ρ(e) already has rank one and no uniqueness theorem for compact-operator modules.
-/
theorem HilbertRepresentation.exists_unitVector_vectorFunctional_eq_of_rankOne
    {A : Type u} [hA : NonUnitalCStarAlgebra A] (π ρ : HilbertRepresentation A)
    (hker : π.kernel = ρ.kernel) (v : π.H) (hv : ‖v‖ = 1) (e : A)
    (he : π.hom e = InnerProductSpace.rankOne ℂ v v) :
    ∃ w : ρ.H, ‖w‖ = 1 ∧
      ∀ a : A, inner ℂ v (π.hom a v) = inner ℂ w (ρ.hom a w) := by
  classical
  have transfer (a b : A) (h : π.hom a = π.hom b) : ρ.hom a = ρ.hom b := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply (ρ.mem_kernel_iff _).mp
    rw [← hker]
    apply (π.mem_kernel_iff _).mpr
    simp only [map_sub, h, sub_self]
  have hvv : inner ℂ v v = 1 := by simp [inner_self_eq_norm_sq_to_K, hv]
  have hstar : star (ρ.hom e) = ρ.hom e := by
    rw [← map_star]
    apply transfer
    simp [map_star, he, ContinuousLinearMap.star_eq_adjoint]
  have hidem : ρ.hom e * ρ.hom e = ρ.hom e := by
    rw [← map_mul]
    apply transfer
    rw [map_mul, he]
    exact InnerProductSpace.isIdempotentElem_rankOne_self hv
  have hcorner (a : A) :
      ρ.hom e * ρ.hom a * ρ.hom e = (inner ℂ v (π.hom a v)) • ρ.hom e := by
    rw [← map_mul, ← map_mul, ← map_smul]
    apply transfer
    ext x
    simp [map_mul, map_smul, he, InnerProductSpace.rankOne_apply, smul_smul, mul_comm]
  have hne : ρ.hom e ≠ 0 := by
    intro h
    have hp : π.hom e = 0 := (π.mem_kernel_iff _).mp
      (hker ▸ (ρ.mem_kernel_iff _).mpr h)
    have hvne : v ≠ 0 := by intro hz; simp [hz] at hv
    exact InnerProductSpace.rankOne_ne_zero hvne hvne (he.symm.trans hp)
  obtain ⟨x, hx⟩ : ∃ x : ρ.H, ρ.hom e x ≠ 0 := by
    by_contra! h
    exact hne (ContinuousLinearMap.ext h)
  let w : ρ.H := (‖ρ.hom e x‖⁻¹ : ℂ) • ρ.hom e x
  have hw : ‖w‖ = 1 := norm_smul_inv_norm hx
  have hew : ρ.hom e w = w := by
    have hxfix := congrArg (fun T : ρ.H →L[ℂ] ρ.H ↦ T x) hidem
    change ρ.hom e ((‖ρ.hom e x‖⁻¹ : ℂ) • ρ.hom e x) = _
    rw [map_smul]
    exact congrArg (fun y : ρ.H ↦ (‖ρ.hom e x‖⁻¹ : ℂ) • y) hxfix
  refine ⟨w, hw, fun a ↦ ?_⟩
  have hc := congrArg (fun T : ρ.H →L[ℂ] ρ.H ↦ inner ℂ w (T w)) (hcorner a)
  have hadj : ContinuousLinearMap.adjoint (ρ.hom e) = ρ.hom e := by
    simpa only [ContinuousLinearMap.star_eq_adjoint] using hstar
  have hww : inner ℂ w w = 1 := by simp [inner_self_eq_norm_sq_to_K, hw]
  simp only [mul_apply_eq_comp, smul_apply, hew, inner_smul_right, hww, mul_one] at hc
  rw [← ContinuousLinearMap.adjoint_inner_left, hadj, hew] at hc
  exact hc.symm

end Toolkit.Tricks.Analysis.Normed
