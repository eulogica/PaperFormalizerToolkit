module

public import Mathlib.Analysis.CStarAlgebra.Hom
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.Representation

/-!
# Representation norms and distance to the kernel

This analytic layer does not use primitive-spectrum topology or irreducibility. It
separates contractivity, already available in Mathlib, from the converse estimate
needed to identify a represented norm with the quotient-distance definition.
-/

public section

universe u

namespace Toolkit.Tricks.Analysis.Normed

variable {A : Type u} [hA : NonUnitalCStarAlgebra A]

/-- For [a Hilbert-space representation of a complex C*-algebra](hyp:A,hA,π) and
[an algebra element](hyp:a), [the represented norm is at most the distance to the
kernel](goal). -/
theorem HilbertRepresentation.norm_hom_le_infDist_kernel (π : HilbertRepresentation A) (a : A) :
    ‖π.hom a‖ ≤ Metric.infDist a (π.kernel : Set A) := by
  apply (Metric.le_infDist ⟨0, π.kernel.zero_mem⟩).mpr
  intro b hb
  have hb0 := (π.mem_kernel_iff b).mp hb
  simpa only [dist_eq_norm, map_sub, hb0, sub_zero] using
    (NonUnitalStarAlgHom.norm_apply_le π.hom (a - b))

/-- For [a Hilbert-space representation of a complex C*-algebra](hyp:A,hA,π) and
[an algebra element](hyp:a), [the distance to the kernel is at most the represented
norm](goal).

The reverse estimate is the analytic obligation. One route is to construct the
closed-kernel C*-quotient and apply NonUnitalStarAlgHom.norm_map to the induced
injective homomorphism. Do not assume that π is injective. An alternative avoids
quotient infrastructure: for t > ‖π(a)‖, cut off star a * a above t². Functional
calculus supplies an element of the kernel whose distance from a is at most t;
then let t decrease to ‖π(a)‖. NonUnitalStarAlgHom.map_cfcₙ transports the cutoff.
For r = t² > 0 the scalar function g(s) = 1 - r / max r s vanishes at
zero and is continuous on the real axis. The candidate is
a * cfcₙ g (star a * a); its represented image vanishes, and the C*-identity
reduces the remainder estimate to the scalar bound s * (1 - g(s))² ≤ r for s ≥ 0.
-/
theorem HilbertRepresentation.infDist_kernel_le_norm_hom (π : HilbertRepresentation A) (a : A) :
    Metric.infDist a (π.kernel : Set A) ≤ ‖π.hom a‖ := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro t ht
  have ht0 : 0 < t := lt_of_le_of_lt (norm_nonneg _) ht
  let r : ℝ := t ^ 2
  have hr : 0 < r := sq_pos_of_pos ht0
  let g : ℝ → ℝ := fun s ↦ 1 - r / max r s
  have hg : Continuous g := continuous_const.sub
    (continuous_const.div (continuous_const.max continuous_id)
      (fun s ↦ ne_of_gt (lt_of_lt_of_le hr (le_max_left r s))))
  have hg0 : g 0 = 0 := by simp [g, max_eq_left hr.le, ne_of_gt hr]
  let b := star a * a
  have hb : IsSelfAdjoint b := .star_mul_self a
  let c := cfcₙ g b
  have hc : star c = c := IsSelfAdjoint.cfcₙ.star_eq
  have hmap : π.hom c = 0 := by
    rw [show π.hom c = cfcₙ g (π.hom b) from
      π.hom.map_cfcₙ g b hg.continuousOn hg0 π.continuous_hom hb (hb.map π.hom)]
    calc
      cfcₙ g (π.hom b) = cfcₙ (fun _ : ℝ ↦ 0) (π.hom b) := by
        apply cfcₙ_congr
        intro s hs
        have hs' := NonUnitalIsometricContinuousFunctionalCalculus.norm_quasispectrum_le
          (π.hom b) hs (hb.map π.hom)
        have hn : ‖π.hom b‖ < r := by
          simp only [b, map_mul, map_star, CStarRing.norm_star_mul_self]
          dsimp [r]
          nlinarith [norm_nonneg (π.hom a)]
        have hsle : s ≤ r := (le_abs_self s).trans ((Real.norm_eq_abs s ▸ hs').trans hn.le)
        simp [g, max_eq_left hsle, ne_of_gt hr]
      _ = 0 := cfcₙ_const_zero ℝ _
  have hmem : a * c ∈ π.kernel := by
    apply (π.mem_kernel_iff _).mpr
    rw [map_mul, hmap, mul_zero]
  let f : ℝ → ℝ := fun s ↦ s - s * g s - g s * s + g s * s * g s
  have hcalc : cfcₙ f b = star (a - a * c) * (a - a * c) := by
    dsimp [f]
    rw [cfcₙ_add (fun s : ℝ ↦ s - s * g s - g s * s) (fun s ↦ g s * s * g s) b
        ((continuous_id.sub (continuous_id.mul hg)).sub (hg.mul continuous_id)).continuousOn
        (by simp) ((hg.mul continuous_id).mul hg).continuousOn (by simp),
      cfcₙ_sub (fun s : ℝ ↦ s - s * g s) (fun s ↦ g s * s) b
        (continuous_id.sub (continuous_id.mul hg)).continuousOn (by simp)
        (hg.mul continuous_id).continuousOn (by simp),
      cfcₙ_sub (fun s : ℝ ↦ s) (fun s ↦ s * g s) b
        continuous_id.continuousOn rfl (continuous_id.mul hg).continuousOn (by simp),
      cfcₙ_mul (fun s : ℝ ↦ s) g b continuous_id.continuousOn rfl hg.continuousOn hg0,
      cfcₙ_mul (fun s : ℝ ↦ g s * s) g b
        (hg.mul continuous_id).continuousOn (by simp) hg.continuousOn hg0,
      cfcₙ_mul g (fun s : ℝ ↦ s) b hg.continuousOn hg0 continuous_id.continuousOn rfl,
      cfcₙ_id' ℝ b hb]
    change b - b * c - c * b + c * b * c = _
    dsimp [b]
    simp only [star_sub, star_mul, hc]
    noncomm_ring
  have hnorm : ‖star (a - a * c) * (a - a * c)‖ ≤ r := by
    rw [← hcalc]
    apply norm_cfcₙ_le
    intro s hs
    have hs0 : 0 ≤ s := by
      let _ := CStarAlgebra.spectralOrder A
      have := CStarAlgebra.spectralOrderedRing A
      exact quasispectrum_nonneg_of_nonneg b (star_mul_self_nonneg a) s hs
    have hf : f s = s * (r / max r s) ^ 2 := by dsimp [f, g]; ring
    rw [hf, Real.norm_of_nonneg (mul_nonneg hs0 (sq_nonneg _))]
    by_cases hsr : s ≤ r
    · rw [max_eq_left hsr, div_self (ne_of_gt hr), one_pow, mul_one]
      exact hsr
    · have hrs : r ≤ s := le_of_not_ge hsr
      have hspos : 0 < s := hr.trans_le hrs
      rw [max_eq_right hrs, div_pow, ← mul_div_assoc]
      apply (div_le_iff₀ (sq_pos_of_pos hspos)).mpr
      nlinarith [mul_nonneg (mul_nonneg hr.le hspos.le) (sub_nonneg.mpr hrs)]
  have hdist : ‖a - a * c‖ ≤ t := by
    rw [CStarRing.norm_star_mul_self] at hnorm
    dsimp [r] at hnorm
    nlinarith [norm_nonneg (a - a * c)]
  exact (Metric.infDist_le_dist_of_mem hmem).trans (by simpa only [dist_eq_norm] using hdist)

/-- For [a Hilbert-space representation of a complex C*-algebra](hyp:A,hA,π) and
[an algebra element](hyp:a), [its represented norm equals its distance to the kernel](goal). -/
theorem HilbertRepresentation.norm_hom_eq_infDist_kernel (π : HilbertRepresentation A) (a : A) :
    ‖π.hom a‖ = Metric.infDist a (π.kernel : Set A) :=
  le_antisymm (π.norm_hom_le_infDist_kernel a) (π.infDist_kernel_le_norm_hom a)

end Toolkit.Tricks.Analysis.Normed
