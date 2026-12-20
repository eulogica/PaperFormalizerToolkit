module

public import Mathlib.Analysis.CStarAlgebra.ApproximateUnit
public import Mathlib.RingTheory.TwoSidedIdeal.Basic

/-!
# Scalar and adjoint stability of closed two-sided ideals

An algebraic two-sided ideal is initially only an additive subgroup stable under left and
right multiplication. Norm closure supplies complex scalar stability and adjoint stability.
These are prerequisites for constructing a genuine C*-quotient, rather than assuming that
an arbitrary algebraic ideal already has a quotient complex star algebra.
-/

public section

universe u

namespace Papers.LiminaryCharacterization20261113.Helpers

/-- In [a complex C*-algebra](hyp:A,hA), a [norm-closed two-sided ideal](hyp:I,hI)
[contains every complex scalar multiple of each of its elements](goal). -/
theorem smul_mem_closedTwoSidedIdeal {A : Type u} [hA : NonUnitalCStarAlgebra A]
    (I : TwoSidedIdeal A) (hI : IsClosed (I : Set A)) :
    ∀ (c : ℂ) (x : A), x ∈ I → c • x ∈ I := by
  let := CStarAlgebra.spectralOrder A
  let := CStarAlgebra.spectralOrderedRing A
  intro c x hx
  have ht := ((CStarAlgebra.increasingApproximateUnit A).tendsto_mul_right x).const_smul c
  apply hI.mem_of_tendsto ht
  exact Filter.Eventually.of_forall fun y ↦ by
    change c • (y * x) ∈ I
    simpa only [smul_mul_assoc] using I.mul_mem_left (c • y) x hx

/-- In [a complex C*-algebra](hyp:A,hA), a [norm-closed two-sided ideal](hyp:I,hI)
[contains the adjoint of each of its elements](goal).

First obtain the positive square root of the adjoint square inside the closed ideal
using continuous functional calculus with functions vanishing at zero. Approximation
by products then recovers the adjoint. Scalar stability is proved above, so it must not
be added as an extra hypothesis. This is the lowest open quotient-algebra layer.
-/
theorem star_mem_closedTwoSidedIdeal {A : Type u} [hA : NonUnitalCStarAlgebra A]
    (I : TwoSidedIdeal A) (hI : IsClosed (I : Set A)) :
    ∀ x : A, x ∈ I → star x ∈ I := by
  -- Only this smaller subalgebra is known to be closed under adjoints at this stage.
  let J : NonUnitalStarSubalgebra ℂ A :=
    { carrier := {a | a ∈ I ∧ star a ∈ I}
      zero_mem' := by simp
      add_mem' := fun ha hb ↦ by
        exact ⟨I.add_mem ha.1 hb.1, by simpa using I.add_mem ha.2 hb.2⟩
      mul_mem' := fun ha hb ↦ by
        exact ⟨I.mul_mem_left _ _ hb.1, by
          simpa using I.mul_mem_left _ _ ha.2⟩
      smul_mem' := fun c a ha ↦ by
        exact ⟨smul_mem_closedTwoSidedIdeal I hI c a ha.1, by
          simpa using smul_mem_closedTwoSidedIdeal I hI (star c) (star a) ha.2⟩
      star_mem' := fun ha ↦ ⟨ha.2, by simpa using ha.1⟩ }
  have hJ : IsClosed (J : Set A) := hI.inter (hI.preimage continuous_star)
  let : IsClosed (J : Set A) := hJ
  let := CStarAlgebra.spectralOrder J
  let := CStarAlgebra.spectralOrderedRing J
  intro x hx
  let b : J := ⟨star x * x, I.mul_mem_left _ _ hx, by
    simpa using I.mul_mem_left (star x) x hx⟩
  let l := CStarAlgebra.approximateUnit J
  have hu := CStarAlgebra.increasingApproximateUnit J
  have hb : Filter.Tendsto (fun e : J ↦ (e : A) * (star x * x)) l
      (nhds (star x * x)) :=
    continuous_subtype_val.tendsto b |>.comp (hu.tendsto_mul_right b)
  have hd : Filter.Tendsto (fun e : J ↦ ‖star x * x - (e : A) * (star x * x)‖) l
      (nhds 0) := by
    simpa only [sub_self, norm_zero] using
      ((tendsto_const_nhds (x := star x * x)).sub hb).norm
  have hs : Filter.Tendsto
      (fun e : J ↦ Real.sqrt (2 * ‖star x * x - (e : A) * (star x * x)‖)) l
      (nhds 0) := by
    simpa only [Function.comp_def, mul_zero, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp (hd.const_mul 2)
  have ht : Filter.Tendsto (fun e : J ↦ (e : A) * star x) l (nhds (star x)) := by
    -- The C*-identity bounds the squared error by twice the error on `star x * x ∈ J`.
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hs
    filter_upwards [hu.eventually_star_eq, hu.eventually_norm] with e he hn
    have he' : star (e : A) = (e : A) := congrArg Subtype.val he
    rw [norm_sub_rev]
    apply (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr
    calc
      ‖star x - (e : A) * star x‖ ^ 2 =
          ‖(star x * x - (e : A) * (star x * x)) -
            (star x * x - (e : A) * (star x * x)) * (e : A)‖ := by
        rw [sq, ← CStarRing.norm_self_mul_star]
        congr 1
        simp only [star_sub, star_mul, star_star, he', mul_sub, sub_mul, mul_assoc]
      _ ≤ ‖star x * x - (e : A) * (star x * x)‖ +
          ‖(star x * x - (e : A) * (star x * x)) * (e : A)‖ := norm_sub_le _ _
      _ ≤ 2 * ‖star x * x - (e : A) * (star x * x)‖ := by
        have hm := norm_mul_le (star x * x - (e : A) * (star x * x)) (e : A)
        have hn' : ‖(e : A)‖ ≤ 1 := hn
        nlinarith [norm_nonneg (star x * x - (e : A) * (star x * x))]
  apply hI.mem_of_tendsto ht
  exact Filter.Eventually.of_forall fun e ↦ I.mul_mem_right _ _ e.property.1

end Papers.LiminaryCharacterization20261113.Helpers
