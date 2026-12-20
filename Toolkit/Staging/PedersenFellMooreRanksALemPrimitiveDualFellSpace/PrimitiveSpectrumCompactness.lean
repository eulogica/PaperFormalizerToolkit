module

public import Mathlib.Topology.Compactness.LocallyCompact
public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.IdealDistance
public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.PrimitiveNormAttainment
public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.PrimitiveQuotientNorm
public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.PrimitiveSpectrumTopology

/-!
# Compact neighborhoods and countability of the primitive spectrum

The analytic compactness input is isolated from the elementary topology deductions.
Quotient-norm upper level sets are compact even when primitive ideals are not closed
points. Their open strict level sets furnish smaller neighborhoods. A countable dense
subset of the algebra and positive rational thresholds then suffice for a countable basis.

Source: M. Lupini, arXiv:2509.20980v1, Proposition 2.3 and Definition 3.2.
The source's proof points to Blackadar, II.6.5.6, for upper level compactness.
-/

@[expose] public section

universe u

namespace Toolkit.Tricks.Analysis.Normed

variable {A : Type u} [hA : NonUnitalCStarAlgebra A]

open scoped Topology

/-- In a [complex C*-algebra](hyp:A,hA), for [an element](hyp:a) and
[a positive real threshold](hyp:r,hr), [the primitive ideals where the element's quotient
norm is at least the threshold form a compact set](goal).

This is compactness without Hausdorffness, not closedness of the level set. A proof
needs the state-space or ideal-lattice compactness argument; lower semicontinuity alone
does not prove it. No separability assumption is needed for this compactness theorem.
-/
theorem isCompact_primitiveQuotientNorm_ge (a : A) (r : ℝ) (hr : 0 < r) :
    IsCompact {p : PrimitiveSpectrum A | r ≤ primitiveQuotientNorm p a} := by
  classical
  apply isCompact_iff_finite_subcover.mpr
  intro ι U hU hcover
  have hclosed (i : ι) := (isClosed_primitiveSpectrum_iff (U i)ᶜ).mp
    (hU i).isClosed_compl
  choose I hI using hclosed
  have hsmall : Metric.infDist a ((⨆ i, (I i).val : TwoSidedIdeal A) : Set A) < r := by
    by_contra hn
    have hle := le_of_not_gt hn
    obtain ⟨p, hpI, hnorm⟩ := exists_primitiveQuotientNorm_eq_infDist
      (⨆ i, (I i).val) a (hr.trans_le hle)
    have hp : r ≤ primitiveQuotientNorm p a := hnorm ▸ hle
    obtain ⟨i, hpi⟩ := Set.mem_iUnion.mp (hcover hp)
    have hpnot : p ∈ (U i)ᶜ := by
      rw [hI i]
      exact le_trans (le_iSup (fun j ↦ (I j).val) i) hpI
    exact hpnot hpi
  obtain ⟨F, hF⟩ := exists_finset_infDist_iSup_lt (fun i ↦ (I i).val) a r hsmall
  refine ⟨F, ?_⟩
  intro p hp
  by_contra hn
  have hpI : (⨆ i ∈ F, (I i).val) ≤ p.val := by
    apply iSup_le
    intro i
    apply iSup_le
    intro hi
    have hpnot : p ∈ (U i)ᶜ := by
      intro hpi
      exact hn (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi, hpi⟩⟩)
    rw [hI i] at hpnot
    exact hpnot
  have hdist : primitiveQuotientNorm p a ≤
      Metric.infDist a ((⨆ i ∈ F, (I i).val : TwoSidedIdeal A) : Set A) :=
    Metric.infDist_le_infDist_of_subset hpI ⟨0, (⨆ i ∈ F, (I i).val).zero_mem⟩
  exact (not_lt_of_ge hp) (hdist.trans_lt hF)

/-- The [primitive spectrum of a complex C*-algebra](hyp:A,hA)
[has a basis of compact neighborhoods at each point](goal).

Use isTopologicalBasis_primitiveQuotientNorm. Inside a basic neighborhood with threshold r,
choose a larger threshold s below the value at the point. The compact set with quotient
norm at least s is a neighborhood of that point and is contained in the original basic set.
-/
theorem primitiveSpectrum_locallyCompactSpace : LocallyCompactSpace (PrimitiveSpectrum A) := by
  refine ⟨fun p N hN ↦ ?_⟩
  obtain ⟨U, ⟨a, r, hr, rfl⟩, hp, hUN⟩ :=
    isTopologicalBasis_primitiveQuotientNorm.mem_nhds_iff.mp hN
  obtain ⟨s, hrs, hsp⟩ := exists_between (show r < primitiveQuotientNorm p a from hp)
  refine ⟨{q | s ≤ primitiveQuotientNorm q a}, ?_, ?_,
    isCompact_primitiveQuotientNorm_ge a s (hr.trans hrs)⟩
  · exact Filter.mem_of_superset ((isOpen_primitiveQuotientNorm_gt a s).mem_nhds hsp)
      (fun q hq ↦ (show s ≤ primitiveQuotientNorm q a from le_of_lt hq))
  · intro q hq
    exact hUN (hrs.trans_le hq)

/-- If a [complex C*-algebra](hyp:A,hA) [is separable](hyp:hsep), then
[its primitive spectrum has a countable basis of open sets](goal).

Use the quotient-norm basis with elements from a countable dense subset of the algebra
and positive rational thresholds. Distance from a fixed ideal is Lipschitz in the algebra
element, uniformly in the ideal; this proves that the restricted family is still a basis.
-/
theorem primitiveSpectrum_secondCountableTopology [hsep : TopologicalSpace.SeparableSpace A] :
    SecondCountableTopology (PrimitiveSpectrum A) := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense A
  let B : Set (Set (PrimitiveSpectrum A)) :=
    {U | ∃ b ∈ D, ∃ s : ℚ, 0 < s ∧ U = {p | (s : ℝ) < primitiveQuotientNorm p b}}
  have hBc : B.Countable := by
    apply Set.Countable.mono (s₂ := (D ×ˢ (Set.univ : Set ℚ)).image
      (fun bs ↦ {p : PrimitiveSpectrum A | (bs.2 : ℝ) < primitiveQuotientNorm p bs.1}))
    · rintro U ⟨b, hb, s, hs, rfl⟩
      exact ⟨(b, s), ⟨hb, Set.mem_univ _⟩, rfl⟩
    · exact (hDc.prod Set.countable_univ).image _
  have hBb : TopologicalSpace.IsTopologicalBasis B := by
    apply isTopologicalBasis_primitiveQuotientNorm.isTopologicalBasis_of_exists_subset
    · rintro U ⟨b, hb, s, hs, rfl⟩
      exact isOpen_primitiveQuotientNorm_gt b (s : ℝ)
    · rintro U ⟨a, r, hr, rfl⟩ p hp
      obtain ⟨b, hb, s, hs, hsp, hsub⟩ :=
        exists_primitiveQuotientNorm_dense_refinement D hDd p a r hr hp
      exact ⟨{q | (s : ℝ) < primitiveQuotientNorm q b}, ⟨b, hb, s, hs, rfl⟩, hsp, hsub⟩
  exact hBb.secondCountableTopology hBc

/-- A [topological space](hyp:X,hX) [is a Fell space](goal) when [every point has a basis
of compact neighborhoods](step:1), [the open sets admit a countable basis](step:2), and
[distinct points are distinguished by an open set](step:3). -/
def IsFellSpace (X : Type*) [hX : TopologicalSpace X] : Prop :=
  LocallyCompactSpace X ∧ SecondCountableTopology X ∧ T0Space X

end Toolkit.Tricks.Analysis.Normed
