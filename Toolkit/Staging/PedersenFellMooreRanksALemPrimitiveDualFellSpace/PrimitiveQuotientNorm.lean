module

public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.PrimitiveSpectrumBasic

/-!
# Elementary quotient-distance estimates

These metric facts require neither semicontinuity in the primitive ideal nor Type I.
Positivity detects nonmembership in a closed primitive ideal. The Lipschitz bound is
uniform in the ideal and is the approximation input for a countable Jacobson basis.
-/

public section

universe u

namespace Toolkit.Tricks.Analysis.Normed

variable {A : Type u} [hA : NonUnitalCStarAlgebra A]

/-- For [a primitive ideal in a complex C*-algebra](hyp:A,hA,p) and
[an algebra element](hyp:a), [the quotient norm is nonnegative](goal). -/
theorem primitiveQuotientNorm_nonneg (p : PrimitiveSpectrum A) (a : A) :
    0 ≤ primitiveQuotientNorm p a :=
  Metric.infDist_nonneg

/-- For [a primitive ideal in a complex C*-algebra](hyp:A,hA,p) and
[an algebra element](hyp:a), [the quotient norm is positive exactly when the element
does not belong to that ideal](goal).

Use PrimitiveSpectrum.isClosed_ideal and IsClosed.notMem_iff_infDist_pos.
The ideal is nonempty because it contains zero; no representation norm theorem is needed.
-/
theorem primitiveQuotientNorm_pos_iff (p : PrimitiveSpectrum A) (a : A) :
    0 < primitiveQuotientNorm p a ↔ a ∉ p.val := by
  exact (p.isClosed_ideal.notMem_iff_infDist_pos ⟨0, p.val.zero_mem⟩).symm

/-- For [a primitive ideal in a complex C*-algebra](hyp:A,hA,p),
[taking the quotient norm changes distances by at most a factor of one](goal).

Reuse Metric.lipschitz_infDist_pt. Its constant is independent of the primitive ideal,
which later lets a dense countable family of algebra elements replace all elements.
-/
theorem lipschitz_primitiveQuotientNorm (p : PrimitiveSpectrum A) :
    LipschitzWith 1 (primitiveQuotientNorm p) := by
  exact Metric.lipschitz_infDist_pt (p.val : Set A)

/-- In a [complex C*-algebra](hyp:A,hA), let [a set of algebra elements be dense](hyp:D,hD).
Given [a primitive ideal](hyp:p), [an algebra element](hyp:a), and
[a positive threshold](hyp:r,hr) [below its quotient norm at that ideal](hyp:hp),
[a dense-set element and a positive rational threshold give a superlevel neighborhood
of that ideal contained in the original superlevel set](goal).

Choose a positive error smaller than one third of the gap at p, approximate a by an
element b of D, and choose a rational threshold between r plus the error and the
quotient norm of b at p. Apply the Lipschitz bound at every primitive ideal to obtain
containment. This is a metric refinement lemma; it does not require these sets to be
open. Separability later supplies a countable D.
-/
theorem exists_primitiveQuotientNorm_dense_refinement (D : Set A) (hD : Dense D)
    (p : PrimitiveSpectrum A) (a : A) (r : ℝ) (hr : 0 < r)
    (hp : r < primitiveQuotientNorm p a) :
    ∃ b ∈ D, ∃ s : ℚ, 0 < s ∧ (s : ℝ) < primitiveQuotientNorm p b ∧
      ∀ q : PrimitiveSpectrum A,
        (s : ℝ) < primitiveQuotientNorm q b → r < primitiveQuotientNorm q a := by
  let ε := (primitiveQuotientNorm p a - r) / 4
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨b, hb, hab⟩ := hD.exists_dist_lt a hε
  have hpab : primitiveQuotientNorm p a ≤ primitiveQuotientNorm p b + dist a b := by
    simpa only [NNReal.coe_one, one_mul] using
      (lipschitz_primitiveQuotientNorm p).le_add_mul a b
  have hgap : r + ε < primitiveQuotientNorm p b := by
    dsimp [ε] at hab ⊢
    linarith
  obtain ⟨s, hrs, hsp⟩ := exists_rat_btwn hgap
  have hs : 0 < (s : ℝ) := by linarith
  refine ⟨b, hb, s, by exact_mod_cast hs, hsp, ?_⟩
  intro q hq
  have hqba : primitiveQuotientNorm q b ≤ primitiveQuotientNorm q a + dist a b := by
    simpa only [NNReal.coe_one, one_mul, dist_comm] using
      (lipschitz_primitiveQuotientNorm q).le_add_mul b a
  linarith

end Toolkit.Tricks.Analysis.Normed
