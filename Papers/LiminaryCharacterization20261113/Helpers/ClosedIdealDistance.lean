module

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.LiminaryCharacterization20261113.Helpers.ClosedIdealStructure

/-!
# The C*-identity for distance to a closed ideal

This is the analytic part of constructing a C*-quotient. It is formulated using
distance in the original algebra, so its proof cannot silently assume a C*-norm on
the quotient that it is meant to construct.
-/

public section

universe u

namespace Papers.LiminaryCharacterization20261113.Helpers

/-- In [a complex C*-algebra](hyp:A,hA), the distance of [an element](hyp:a) to
[a closed two-sided ideal](hyp:I,hI), squared, [is at most the distance of its
adjoint square to that ideal](goal).

The reverse inequality follows from submultiplicativity of the quotient seminorm
and adjoint invariance; this direction is the substantive C*-quotient estimate.
Use the contractive approximate unit of the closed star subalgebra underlying I.
For each element b in I, its approximate unit controls the norm of the compressed
adjoint square by the norm of star a * a - b. The identity for the norm of an
adjoint square then bounds the distance of a to I. Work in the unitization when
writing one minus an approximate-unit element. ClosedIdealStructure supplies both
scalar and adjoint stability; no quotient C*-algebra may be assumed here.
-/
theorem sq_infDist_closedIdeal_le {A : Type u} [hA : NonUnitalCStarAlgebra A]
    (I : TwoSidedIdeal A) (hI : IsClosed (I : Set A)) (a : A) :
    Metric.infDist a (I : Set A) ^ 2 ≤ Metric.infDist (star a * a) (I : Set A) := by
  let J : NonUnitalStarSubalgebra ℂ A :=
    { carrier := I
      zero_mem' := I.zero_mem
      add_mem' := I.add_mem
      mul_mem' := fun _ hb ↦ I.mul_mem_left _ _ hb
      smul_mem' := smul_mem_closedTwoSidedIdeal I hI
      star_mem' := fun hx ↦ star_mem_closedTwoSidedIdeal I hI _ hx }
  have : IsClosed (J : Set A) := hI
  let := CStarAlgebra.spectralOrder A
  let := CStarAlgebra.spectralOrderedRing A
  let := CStarAlgebra.spectralOrder J
  let := CStarAlgebra.spectralOrderedRing J
  let l := CStarAlgebra.approximateUnit J
  have hu := CStarAlgebra.increasingApproximateUnit J
  apply (Metric.le_infDist ⟨0, I.zero_mem⟩).mpr
  intro b hb
  have ht : Filter.Tendsto (fun e : J ↦ (e : A) * b) l (nhds b) :=
    continuous_subtype_val.tendsto (⟨b, hb⟩ : J) |>.comp
      (hu.tendsto_mul_right (⟨b, hb⟩ : J))
  have hd : Filter.Tendsto (fun e : J ↦ ‖star a * a - b‖ + ‖b - (e : A) * b‖) l
      (nhds ‖star a * a - b‖) := by
    simpa using (tendsto_const_nhds (x := ‖star a * a - b‖)).add
      (((tendsto_const_nhds (x := b)).sub ht).norm)
  rw [dist_eq_norm]
  apply ge_of_tendsto hd
  filter_upwards [hu.eventually_nonneg, hu.eventually_norm] with e he hn
  have heA : 0 ≤ (e : A) := by
    have hm := (NonUnitalStarSubalgebraClass.subtype J : J →⋆ₙ+* A).map_le_map_of_map_star he
    simpa using hm
  have heU : 0 ≤ (e.val : Unitization ℂ A) := Unitization.inr_nonneg_iff.mpr heA
  have hnU : ‖(e.val : Unitization ℂ A)‖ ≤ 1 := by
    rw [Unitization.norm_inr]
    exact hn
  have he1 : (e.val : Unitization ℂ A) ≤ 1 :=
    (CStarAlgebra.norm_le_one_iff_of_nonneg _ heU).mp hnU
  have hc : ‖1 - (e.val : Unitization ℂ A)‖ ≤ 1 :=
    (CStarAlgebra.norm_le_one_iff_of_nonneg _ (sub_nonneg.mpr he1)).mpr
      (sub_le_self _ heU)
  have hs : star (e : A) = (e : A) := heA.star_eq
  have hdist : Metric.infDist a (I : Set A) ≤ ‖a - a * (e : A)‖ := by
    simpa only [dist_eq_norm] using
      Metric.infDist_le_dist_of_mem (I.mul_mem_left a (e : A) e.property)
  calc
    Metric.infDist a (I : Set A) ^ 2 ≤ ‖a - a * (e : A)‖ ^ 2 :=
      pow_le_pow_left₀ Metric.infDist_nonneg hdist 2
    _ = ‖(1 - (e.val : Unitization ℂ A)) *
        ((star a * a : A) : Unitization ℂ A) * (1 - (e.val : Unitization ℂ A))‖ := by
      rw [sq, ← CStarRing.norm_star_mul_self, ← Unitization.norm_inr (𝕜 := ℂ)]
      congr 1
      simp only [Unitization.inr_mul, Unitization.inr_sub, Unitization.inr_star,
        star_sub, star_mul, hs, mul_sub, sub_mul, one_mul, mul_one, mul_assoc]
    _ ≤ ‖((star a * a - b : A) : Unitization ℂ A)‖ +
        ‖((b - (e : A) * b : A) : Unitization ℂ A)‖ := by
      let c : Unitization ℂ A := 1 - (e.val : Unitization ℂ A)
      have hsplit : c * ((star a * a : A) : Unitization ℂ A) * c =
          c * ((star a * a - b : A) : Unitization ℂ A) * c +
            ((b - (e : A) * b : A) : Unitization ℂ A) * c := by
        simp only [c, Unitization.inr_sub, Unitization.inr_mul, mul_sub, sub_mul,
          one_mul, mul_one]
        noncomm_ring
      rw [hsplit]
      apply (norm_add_le _ _).trans
      apply add_le_add
      · exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right
          ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hc))
          (norm_nonneg c)).trans (mul_le_of_le_one_right (norm_nonneg _) hc))
      · exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hc)
    _ = ‖star a * a - b‖ + ‖b - (e : A) * b‖ := by
      simp only [Unitization.norm_inr]

end Papers.LiminaryCharacterization20261113.Helpers
