module

public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Tactic.Linarith
public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.IdealQuasiStateBounds
public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.NormAttainingQuasiState
public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.QuasiStateTopology

/-!
# Extracting pure norm-attaining states

The annihilator is a face of the quasi-state space. Maximizing evaluation at an adjoint
square gives another face. Its weak-star compactness and nonemptiness produce a pure
state by the Krein-Milman lemma. This step uses no GNS representation.
-/

public section

universe u

namespace Toolkit.Tricks.Analysis.Normed

variable {A : Type u} [hA : NonUnitalCStarAlgebra A]

/-- For [a two-sided ideal of a complex C*-algebra](hyp:A,hA,I) and [an algebra
element](hyp:a), [the norm-attaining annihilator set is weak-star compact](goal). -/
theorem isCompact_idealNormAttainingQuasiStates (I : TwoSidedIdeal A) (a : A) :
    IsCompact (idealNormAttainingQuasiStates I a) := by
  have hI : IsClosed {f : WeakDual ℂ A | ∀ x ∈ I, f x = 0} :=
    by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦
        isClosed_eq (WeakDual.eval_continuous x) continuous_const
  have ha : IsClosed {f : WeakDual ℂ A |
      f (star a * a) = (Metric.infDist a (I : Set A) ^ 2 : ℂ)} :=
    isClosed_eq (WeakDual.eval_continuous _) continuous_const
  exact (isCompact_quasiStateSpace (A := A)).inter_right (hI.inter ha)

/-- For [a two-sided ideal of a complex C*-algebra](hyp:A,hA,I) and [an algebra
element](hyp:a), [the norm-attaining annihilator set is an extreme subset of the
quasi-state space](goal). -/
theorem isExtreme_idealNormAttainingQuasiStates (I : TwoSidedIdeal A) (a : A) :
    IsExtreme ℝ (quasiStateSpace A) (idealNormAttainingQuasiStates I a) := by
  apply (isExtreme_quasiStateSpace_annihilator I).trans
  refine ⟨fun _ hf ↦ ⟨hf.1, hf.2.1⟩, ?_⟩
  intro f hf g hg k hk hseg
  refine ⟨hf.1, hf.2, ?_⟩
  obtain ⟨s, t, hs, ht, hst, hcomb⟩ := hseg
  have hf_le := quasiState_star_mul_self_le_infDist_sq I a f hf.1 hf.2
  have hg_le := quasiState_star_mul_self_le_infDist_sq I a g hg.1 hg.2
  have hreal := congrArg (fun l : WeakDual ℂ A ↦ (l (star a * a)).re) hcomb
  change (s • f (star a * a) + t • g (star a * a)).re = _ at hreal
  rw [hk.2.2] at hreal
  simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, ← Complex.ofReal_pow,
    Complex.ofReal_re] at hreal
  have heq : (f (star a * a)).re = Metric.infDist a (I : Set A) ^ 2 := by
    nlinarith [mul_nonneg ht.le (sub_nonneg.mpr hg_le)]
  apply Complex.ext
  · simpa only [← Complex.ofReal_pow, Complex.ofReal_re] using heq
  · simpa only [← Complex.ofReal_pow, Complex.ofReal_im] using (hf.1.1 a).2

/-- In [a complex C*-algebra](hyp:A,hA), for [a two-sided ideal](hyp:I) and
[an element at positive distance from that ideal](hyp:a,hpos), [some pure state
vanishes on the ideal and evaluates the element's adjoint square at the square
of that distance](goal). -/
theorem exists_isPureState_eq_infDist_sq (I : TwoSidedIdeal A) (a : A)
    (hpos : 0 < Metric.infDist a (I : Set A)) :
    ∃ f : WeakDual ℂ A, IsPureState f ∧ (∀ x ∈ I, f x = 0) ∧
      f (star a * a) = (Metric.infDist a (I : Set A) ^ 2 : ℂ) := by
  let : LocallyConvexSpace ℝ (WeakDual ℂ A) :=
    (WeakDual.withSeminorms ℂ A).toLocallyConvexSpace
  obtain ⟨f, hf⟩ := (isCompact_idealNormAttainingQuasiStates I a).extremePoints_nonempty
    (idealNormAttainingQuasiStates_nonempty I a)
  have hfn : f ≠ 0 := by
    intro hz
    have hvalue := congrArg Complex.re hf.1.2.2
    rw [hz] at hvalue
    change 0 = ((Metric.infDist a (I : Set A) : ℂ) ^ 2).re at hvalue
    rw [← Complex.ofReal_pow, Complex.ofReal_re] at hvalue
    nlinarith [sq_pos_of_pos hpos]
  have hext := (isExtreme_idealNormAttainingQuasiStates I a).extremePoints_subset_extremePoints hf
  exact ⟨f, ⟨hfn, hext⟩, hf.1.2.1, hf.1.2.2⟩

end Toolkit.Tricks.Analysis.Normed
