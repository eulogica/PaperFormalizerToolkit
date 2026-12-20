module

public import Papers.LiminaryCharacterization20261113.Helpers.PositiveLifts
public import Papers.LiminaryCharacterization20261113.Helpers.Sections
public import Papers.LiminaryCharacterization20261113.Helpers.WeightedRankOne

/-! # Rank-one quotient patches in preliminary algebras

The positive lift plus strictly positive ideal correction supplies a local section.
Its weight agrees with the dimension weight off the quotient hull, and is one on
its surviving support in that hull. Open locality gives the required ordinal bound.
-/

public section

universe u

namespace Papers.LiminaryCharacterization20261113

open Set Helpers

variable {A : Type u} [NonUnitalCStarAlgebra A]

-- @node: localSection_of_quotient_rank_one_patch
/-- Assume [the algebra is separable](hyp:hSep), [it is type I with finite-dimensional
irreducible representations](hyp:hA), and [a two-sided ideal is closed](hyp:hI).
If [a quotient element is positive](hyp:hp), [its representation weight is at most one
everywhere](hyp:hpone), and [its weight at a chosen quotient class is one](hyp:hp₀),
then, assuming [the Archbold–Somerset trace estimate](hyp:htrace), [there is a local
section at the corresponding ambient class whose element has full dimension weight
on the ideal's open spectrum and weight one at all section points outside that
open spectrum](goal). -/
lemma localSection_of_quotient_rank_one_patch (hSep : Separability A)
    (hA : IsPreliminary A) (I : TwoSidedIdeal A) (hI : IsClosed (I : Set A))
    {p : ClosedIdealQuotient I hI} (hp : Positive p)
    (hpone : ∀ q : Spectrum (ClosedIdealQuotient I hI), elementWeight p q ≤ 1)
    (q₀ : Spectrum (ClosedIdealQuotient I hI)) (hp₀ : elementWeight p q₀ = 1)
    (htrace : ArchboldSomersetTraceEstimate.{u, u + 1}) :
    ∃ (V : Set (Spectrum A)) (b : A),
      LocalSection A (quotientDualHomeomorph I hI q₀).1 V b ∧
      (∀ s ∈ idealOpenSet I, elementWeight b s = dimensionWeight A s) ∧
      (∀ s ∈ V, s ∉ idealOpenSet I → elementWeight b s = 1) := by
  obtain ⟨b, hb, hbp, hfull, hhull⟩ := positive_lift_with_full_ideal_support hSep I hI hp
  have hfinite : FiniteWeight (elementWeight b) := by
    intro s
    exact ne_top_of_le_ne_top (hA.2 s) (elementWeight_le_dimensionWeight b s)
  have hsupport : (quotientDualHomeomorph I hI q₀).1 ∈
      Function.support (elementWeight b) := by
    change elementWeight b (quotientDualHomeomorph I hI q₀).1 ≠ 0
    rw [hhull, hp₀]
    exact one_ne_zero
  have hs := localSection_support_of_finiteWeight hb
    (elementWeight_isWeight_of_separable hSep hb htrace) hfinite
    (⟨_, hsupport⟩ : Function.support (elementWeight b))
  refine ⟨Function.support (elementWeight b), b, hs, hfull, ?_⟩
  intro s hs hnot
  have hh : s ∈ dualIdealHull I := by
    change (I : Set A) ⊆ algebraKernel s
    by_contra hn
    exact hnot hn
  let q := (quotientDualHomeomorph I hI).symm ⟨s, hh⟩
  have hq : (quotientDualHomeomorph I hI q).1 = s :=
    congrArg Subtype.val ((quotientDualHomeomorph I hI).apply_symm_apply ⟨s, hh⟩)
  have hle : elementWeight b s ≤ 1 := by
    rw [← hq, hhull]
    exact hpone q
  exact le_antisymm hle (Order.one_le_iff_ne_zero.mpr hs)

-- @node: sectionRank_le_of_quotient_rank_one_patch
/-- Assume [the algebra is separable](hyp:hSep), [it is type I with finite-dimensional
irreducible representations](hyp:hA), [a two-sided ideal is closed](hyp:hI), and
[its open spectrum is the complement of the dimension function's derivative at a
given ordinal stage](hyp:hopen). If [a quotient element is positive](hyp:hp),
[its representation weight is at most one everywhere](hyp:hpone), and [its weight
at a chosen quotient class is one](hyp:hp₀), then, assuming [the Archbold–Somerset
trace estimate](hyp:htrace), [there is a local section at the corresponding ambient
class whose section rank is at most omega times that ordinal stage plus one](goal). -/
lemma sectionRank_le_of_quotient_rank_one_patch (hSep : Separability A)
    (hA : IsPreliminary A) (I : TwoSidedIdeal A) (hI : IsClosed (I : Set A))
    (α : Ordinal.{u + 1})
    (hopen : idealOpenSet I = (weightDerivative (dimensionWeight A) α)ᶜ)
    {p : ClosedIdealQuotient I hI} (hp : Positive p)
    (hpone : ∀ q : Spectrum (ClosedIdealQuotient I hI), elementWeight p q ≤ 1)
    (q₀ : Spectrum (ClosedIdealQuotient I hI)) (hp₀ : elementWeight p q₀ = 1)
    (htrace : ArchboldSomersetTraceEstimate.{u, u + 1}) :
    ∃ (V : Set (Spectrum A)) (b : A),
      LocalSection A (quotientDualHomeomorph I hI q₀).1 V b ∧
      sectionRank V b ≤ omegaMul α + 1 := by
  obtain ⟨V, b, hs, hfull, hone⟩ :=
    localSection_of_quotient_rank_one_patch hSep hA I hI hp hpone q₀ hp₀ htrace
  refine ⟨V, b, hs, ?_⟩
  exact spaceRank_le_of_rank_one_patch (dimensionWeight A)
    (fun s : V ↦ elementWeight b s.1) Subtype.val continuous_subtype_val α
    (fun s ↦ (hs.finiteSupport s.1 s.2).1)
    (fun s hs ↦ hfull s.1 (by rwa [hopen]))
    (fun s hs ↦ hone s.1 s.2 (by simpa only [hopen, mem_compl_iff, not_not] using hs))

end Papers.LiminaryCharacterization20261113
