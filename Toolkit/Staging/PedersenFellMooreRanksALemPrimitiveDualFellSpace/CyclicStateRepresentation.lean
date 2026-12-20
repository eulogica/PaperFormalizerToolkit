module

public import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.QuasiStateBounds
public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.QuasiStateGNS
public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.Representation

/-!
# Cyclic Hilbert-space representations of quasi-states

This is the GNS existence step, with no pure-state or irreducibility assumption.
Mathlib supplies the completed Hilbert space and star homomorphism; the cyclic vector
and its norm are additional obligations, especially for nonunital algebras.
-/

public section

universe u

namespace Toolkit.Tricks.Analysis.Normed

/-- For [a quasi-state on a complex C*-algebra](hyp:A,hA,f,hf),
[there are a Hilbert-space representation and a cyclic vector whose vector functional
is that quasi-state and whose squared norm is its operator norm](goal).

The proof uses Mathlib's completed GNS space and star homomorphism. Riesz representation
provides the cyclic vector, and the dense image of the pre-GNS space proves cyclicity.
The zero quasi-state is allowed; in that case the completed GNS space is zero.
-/
theorem exists_cyclicRepresentation_of_quasiState {A : Type u}
    [hA : NonUnitalCStarAlgebra A] (f : WeakDual ℂ A)
    (hf : f ∈ quasiStateSpace A) :
    ∃ (π : HilbertRepresentation A) (v : π.H),
      ‖v‖ ^ 2 = ‖f.toStrongDual‖ ∧
      (∀ a : A, inner ℂ v (π.hom a v) = f a) ∧
      Dense (Submodule.span ℂ (Set.range (fun a : A ↦ π.hom a v)) : Set π.H) := by
  let := CStarAlgebra.spectralOrder A
  let := CStarAlgebra.spectralOrderedRing A
  let p := quasiStatePositiveLinearMap f hf
  obtain ⟨v, hvnorm, hv⟩ := exists_quasiState_rieszVector f hf
  let π : HilbertRepresentation A :=
    { H := p.GNS
      hom := p.gnsNonUnitalStarAlgHom
      continuous_hom := by
        let := NonUnitalStarAlgHom.instContinuousLinearMapClassComplex
          (F := A →⋆ₙₐ[ℂ] (p.GNS →L[ℂ] p.GNS))
        exact map_continuous _ }
  have hvec (a : A) : inner ℂ v (π.hom a v) = f a := by
    change inner ℂ v (p.gnsNonUnitalStarAlgHom a v) = f a
    rw [quasiState_rieszVector_orbit f hf v hv a]
    exact hv a
  have hupper : ‖v‖ ^ 2 ≤ ‖f.toStrongDual‖ := by
    have hs := Real.sq_sqrt (norm_nonneg f.toStrongDual)
    nlinarith [norm_nonneg v, Real.sqrt_nonneg ‖f.toStrongDual‖]
  have hlower : ‖f.toStrongDual‖ ≤ ‖v‖ ^ 2 := by
    apply f.toStrongDual.opNorm_le_bound (sq_nonneg _)
    intro a
    change ‖f a‖ ≤ _
    rw [← hvec a]
    calc
      ‖inner ℂ v (π.hom a v)‖ ≤ ‖v‖ * ‖π.hom a v‖ := norm_inner_le_norm _ _
      _ ≤ ‖v‖ * (‖π.hom a‖ * ‖v‖) := by
        exact mul_le_mul_of_nonneg_left ((π.hom a).le_opNorm v) (norm_nonneg v)
      _ ≤ ‖v‖ * (‖a‖ * ‖v‖) := by
        gcongr
        exact NonUnitalStarAlgHom.norm_apply_le π.hom a
      _ = ‖v‖ ^ 2 * ‖a‖ := by ring
  exact ⟨π, v, le_antisymm hupper hlower, hvec,
    quasiState_rieszVector_dense_span f hf v hv⟩

end Toolkit.Tricks.Analysis.Normed
