module

public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.PrimitiveSpectrumBasic
public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.PureStateNormAttainment
public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.PureStateRepresentation
public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.RepresentationNorm

/-!
# Attaining a quotient norm at a primitive ideal

This analytic layer separates primitive representation existence from the finite-support
and finite-subcover arguments. It is the part of primitive-spectrum compactness that
cannot follow from lower semicontinuity alone.
-/

public section

universe u

namespace Toolkit.Tricks.Analysis.Normed

/-- In [a complex C*-algebra](hyp:A,hA), given [a two-sided ideal](hyp:I) and
[an element at positive distance from that ideal](hyp:a,hpos), [some primitive ideal
containing the ideal has the same distance from the element](goal).

The ideal need not be closed. PureStateNormAttainment extracts a pure norm-attaining
functional from the weak-star compact quasi-state space. CyclicStateRepresentation
constructs its cyclic GNS representation, and PureStateRepresentation establishes
irreducibility. Vanishing of the functional on the ideal forces the representation
to kill the ideal, by density of the cyclic orbit. The vector norm bound gives exact
attainment of the distance by the represented operator. Approximate attainment would
not suffice at the compact level-set boundary. The lower analytic helpers remain
separate obligations; do not redispatch this assembled theorem.
-/
theorem exists_primitiveQuotientNorm_eq_infDist {A : Type u}
    [hA : NonUnitalCStarAlgebra A] (I : TwoSidedIdeal A) (a : A)
    (hpos : 0 < Metric.infDist a (I : Set A)) :
    ∃ p : PrimitiveSpectrum A, I ≤ p.val ∧
      primitiveQuotientNorm p a = Metric.infDist a (I : Set A) := by
  obtain ⟨f, hpure, hI, ha⟩ := exists_isPureState_eq_infDist_sq I a hpos
  obtain ⟨π, v, hvnorm, hvector, hcyclic⟩ :=
    exists_cyclicRepresentation_of_quasiState f hpure.2.1
  have hirred := π.isIrreducible_of_isPureState f v hpure hvector hcyclic
  have hsquare (b : A) : inner ℂ (π.hom b v) (π.hom b v) = f (star b * b) := by
    simpa only [map_mul, map_star, mul_apply_eq_comp,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
      using hvector (star b * b)
  have hker : I ≤ π.kernel := by
    intro x hx
    apply (π.mem_kernel_iff x).mpr
    apply ContinuousLinearMap.ext_on hcyclic
    rintro _ ⟨b, rfl⟩
    have hz := hsquare (x * b)
    rw [hI _ (I.mul_mem_left _ _ (I.mul_mem_right _ _ hx))] at hz
    have hnorm : ‖π.hom (x * b) v‖ ^ 2 = 0 := by
      calc
        _ = (inner ℂ (π.hom (x * b) v) (π.hom (x * b) v)).re :=
          norm_sq_eq_re_inner (𝕜 := ℂ) _
        _ = 0 := congrArg Complex.re hz
    have hvzero : π.hom (x * b) v = 0 := by
      apply norm_eq_zero.mp
      nlinarith [norm_nonneg (π.hom (x * b) v)]
    simpa only [map_mul, mul_apply_eq_comp, zero_apply] using hvzero
  refine ⟨⟨π.kernel, ⟨π, hirred⟩, rfl⟩, hker, ?_⟩
  change Metric.infDist a (π.kernel : Set A) = Metric.infDist a (I : Set A)
  rw [← π.norm_hom_eq_infDist_kernel]
  apply le_antisymm
  · exact (π.norm_hom_le_infDist_kernel a).trans
      (Metric.infDist_le_infDist_of_subset hker ⟨0, I.zero_mem⟩)
  · have hv_le : ‖v‖ ≤ 1 := by
      have hbound := hpure.2.1.2
      nlinarith [norm_nonneg v]
    have ha_norm : ‖π.hom a v‖ ^ 2 = Metric.infDist a (I : Set A) ^ 2 := by
      calc
        _ = (inner ℂ (π.hom a v) (π.hom a v)).re := norm_sq_eq_re_inner (𝕜 := ℂ) _
        _ = (f (star a * a)).re := congrArg Complex.re (hsquare a)
        _ = _ := by rw [ha, ← Complex.ofReal_pow, Complex.ofReal_re]
    have hbound : ‖π.hom a v‖ ≤ ‖π.hom a‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_of_le_one_right (norm_nonneg _) hv_le)
    nlinarith [norm_nonneg (π.hom a), norm_nonneg (π.hom a v)]

end Toolkit.Tricks.Analysis.Normed
