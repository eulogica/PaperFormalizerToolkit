module

public import Mathlib.Analysis.Normed.Operator.Extend
public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.Representation

/-!
# Unitary intertwiners from equal vector functionals

Equal vector functionals give equal inner products between orbit vectors. An isometry
between the two dense cyclic orbits therefore extends to the full Hilbert spaces.
This result uses neither Type I nor a quotient algebra.
-/

public section

universe u

namespace Toolkit.Tricks.Analysis.Normed

/-- For [two irreducible representations of a complex C*-algebra](hyp:A,hA,π,ρ),
if [nonzero vectors in their Hilbert spaces](hyp:v,w,hv,hw) [give the same vector
functional on the algebra](hyp:hinner), then [there is a surjective complex linear
isometry intertwining the two representations](goal).

Evaluate the equality at the product of the adjoint of a and b to obtain equality of
inner products of orbit vectors. The orbit is itself a linear-map range, so a span of
formal generators is unnecessary. Define the isometry on the range by sending the
orbit of v to the orbit of w, using the norm identity for well-definedness.
IrreducibleRepresentation.dense_orbit_span supplies density, and
LinearEquiv.extendOfIsometry supplies extension. Prove intertwining first on orbit
vectors by multiplicativity and then on the full space by continuity.
-/
theorem IrreducibleRepresentation.exists_unitaryIntertwiner_of_vectorFunctional_eq
    {A : Type u} [hA : NonUnitalCStarAlgebra A] (π ρ : IrreducibleRepresentation A)
    (v : π.val.H) (w : ρ.val.H) (hv : v ≠ 0) (hw : w ≠ 0)
    (hinner : ∀ a : A, inner ℂ v (π.val.hom a v) = inner ℂ w (ρ.val.hom a w)) :
    ∃ U : π.val.H ≃ₗᵢ[ℂ] ρ.val.H,
      ∀ (a : A) (z : π.val.H), U (π.val.hom a z) = ρ.val.hom a (U z) := by
  classical
  let f : A →ₗ[ℂ] π.val.H :=
    { toFun := fun a ↦ π.val.hom a v
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  let g : A →ₗ[ℂ] ρ.val.H :=
    { toFun := fun a ↦ ρ.val.hom a w
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  have hip (a b : A) : inner ℂ (f a) (f b) = inner ℂ (g a) (g b) := by
    simpa only [f, g, LinearMap.coe_mk, AddHom.coe_mk, map_mul, map_star, mul_apply_eq_comp,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
      using hinner (star a * b)
  have hn (a : A) : ‖f a‖ = ‖g a‖ := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ), hip]
  have hk : f.ker = g.ker := by
    ext a
    simp only [LinearMap.mem_ker]
    exact (norm_eq_zero.symm.trans ((hn a).congr_left)).trans norm_eq_zero
  let e : f.range ≃ₗ[ℂ] g.range :=
    f.quotKerEquivRange.symm.trans
      ((Submodule.quotEquivOfEq _ _ hk).trans g.quotKerEquivRange)
  have he (a : A) : (e ⟨f a, LinearMap.mem_range_self f a⟩ : ρ.val.H) = g a := by
    simp [e, LinearMap.quotKerEquivRange_symm_apply_image,
      LinearMap.quotKerEquivRange_apply_mk]
  have hd₁ : DenseRange f.range.subtype := by
    have h := π.dense_orbit_span v hv
    change Dense (Submodule.span ℂ (Set.range f) : Set π.val.H) at h
    rw [← LinearMap.coe_range, Submodule.span_eq] at h
    exact h.denseRange_val
  have hd₂ : DenseRange g.range.subtype := by
    have h := ρ.dense_orbit_span w hw
    change Dense (Submodule.span ℂ (Set.range g) : Set ρ.val.H) at h
    rw [← LinearMap.coe_range, Submodule.span_eq] at h
    exact h.denseRange_val
  have hen : ∀ x : f.range, ‖g.range.subtype (e x)‖ = ‖f.range.subtype x‖ := by
    rintro ⟨x, a, rfl⟩
    exact (he a ▸ hn a).symm
  let U := e.extendOfIsometry f.range.subtype g.range.subtype hd₁ hd₂ hen
  have hU (a : A) : U (f a) = g a := by
    change U (f.range.subtype ⟨f a, LinearMap.mem_range_self f a⟩) = g a
    rw [LinearEquiv.extendOfIsometry_eq]
    exact he a
  refine ⟨U, ?_⟩
  intro a z
  have hmaps : U.toContinuousLinearEquiv.toContinuousLinearMap.comp (π.val.hom a) =
      (ρ.val.hom a).comp U.toContinuousLinearEquiv.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext_on (π.dense_orbit_span v hv)
    rintro _ ⟨b, rfl⟩
    change U (π.val.hom a (f b)) = ρ.val.hom a (U (f b))
    have hm : π.val.hom a (f b) = f (a * b) := by
      simp only [f, LinearMap.coe_mk, AddHom.coe_mk, map_mul,
        mul_apply_eq_comp]
    rw [hm, hU, hU]
    simp only [g, LinearMap.coe_mk, AddHom.coe_mk, map_mul,
      mul_apply_eq_comp]
  exact congrArg (fun T : π.val.H →L[ℂ] ρ.val.H ↦ T z) hmaps

end Toolkit.Tricks.Analysis.Normed
