module

public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.CyclicStateRepresentation

/-!
# Norm bounds for cyclic realizations of quasi-states

The vector-functional identity and cyclicity control the norm of the realizing vector,
including for a nonunital algebra.
-/

public section

universe u

namespace Toolkit.Tricks.Analysis.Normed

/-- In [a Hilbert-space representation of a complex C*-algebra](hyp:A,hA,π), let
[a vector](hyp:v) [realize a quasi-state](hyp:f,hf,hvector) and
[have an orbit with dense complex linear span](hyp:hcyclic). Then
[the vector has norm at most one](goal). -/
theorem HilbertRepresentation.norm_cyclicVector_le_one {A : Type u}
    [hA : NonUnitalCStarAlgebra A] (π : HilbertRepresentation A) (f : WeakDual ℂ A)
    (v : π.H) (hf : f ∈ quasiStateSpace A)
    (hvector : ∀ a : A, inner ℂ v (π.hom a v) = f a)
    (hcyclic : Dense
      (Submodule.span ℂ (Set.range (fun a : A ↦ π.hom a v)) : Set π.H)) :
    ‖v‖ ≤ 1 := by
  let := CStarAlgebra.spectralOrder A
  let := CStarAlgebra.spectralOrderedRing A
  let p := quasiStatePositiveLinearMap f hf
  let T : A →ₗ[ℂ] π.H :=
    { toFun := fun a ↦ π.hom a v
      map_add' := by intro a b; simp
      map_smul' := by intro c a; simp }
  have hd : DenseRange T := by
    apply hcyclic.mono
    change Submodule.span ℂ (Set.range T) ≤ T.range
    exact Submodule.span_le.mpr (fun _ hx ↦ hx)
  have hn (a : A) : ‖p.toPreGNS a‖ = ‖T a‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ)]
    rw [p.preGNS_inner_def]
    change (f (star a * a)).re = (inner ℂ (π.hom a v) (π.hom a v)).re
    rw [← (π.hom a).adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      ← map_star]
    have hm : π.hom (star a) (π.hom a v) = π.hom (star a * a) v := by
      rw [map_mul]; rfl
    rw [hm, hvector]
  have hb (x : π.H) :
      ‖inner ℂ v x‖ ≤ Real.sqrt ‖f.toStrongDual‖ * ‖x‖ := by
    exact hd.induction_on (p := fun x ↦
      ‖inner ℂ v x‖ ≤ Real.sqrt ‖f.toStrongDual‖ * ‖x‖) x
      (isClosed_le (by fun_prop) (by fun_prop)) (fun a ↦ by
        change ‖inner ℂ v (π.hom a v)‖ ≤ _
        rw [hvector]
        have h := quasiState_le_preGNS_norm f hf a
        change ‖f a‖ ≤ Real.sqrt ‖f.toStrongDual‖ * ‖p.toPreGNS a‖ at h
        rwa [hn] at h)
  have h := hb v
  rw [inner_self_eq_norm_sq_to_K] at h
  simp only [norm_pow, RCLike.norm_ofReal, abs_norm] at h
  have hs : Real.sqrt ‖f.toStrongDual‖ ≤ 1 := by
    exact Real.sqrt_le_one.mpr hf.2
  nlinarith [norm_nonneg v, Real.sqrt_nonneg ‖f.toStrongDual‖]

end Toolkit.Tricks.Analysis.Normed
