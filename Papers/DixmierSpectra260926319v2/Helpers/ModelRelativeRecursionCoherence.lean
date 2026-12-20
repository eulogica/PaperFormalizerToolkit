module

public import Papers.DixmierSpectra260926319v2.Helpers.JechModelRelativeRecursion

/-
# Restricting model-relative recursion solutions

A solution on a larger coded domain restricts to a solution on a smaller coded domain when the
smaller domain is predecessor-closed and the two relation codes agree there. This is the coherence
lemma needed before applying uniqueness to compare stage-local recursion graphs.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Helpers.ModelRelativeRecursionCoherence

open Papers.DixmierSpectra260926319v2.ModelTheory
open Papers.DixmierSpectra260926319v2.ForcingSemantics
open Papers.DixmierSpectra260926319v2.Helpers.JechModelRelativeRecursion
open Toolkit.Foundations.SetTheory.ModelInternalRecursion

/-- Restrict a Jech recursion solution to a predecessor-closed subdomain.

The hypotheses keep the stage comparison explicit: smallDomain is contained in bigDomain,
the relations agree on the smaller domain, and every predecessor in the larger stage of an
element of the smaller stage is itself in the smaller stage. The graph restriction is constructed
inside M by Separation. -/
theorem zfcModel_restrictRecursionSolution
    {n : ℕ} (M : ZFCModel)
    (smallDomain bigDomain smallRelation bigRelation bigGraph : M.1.Carrier)
    (params : Fin n → M.1.Carrier)
    (operation : MembershipLanguage.BoundedFormula Empty (n + 3))
    (hBig : IsModelRelativeRecursionSolution M bigDomain bigRelation bigGraph params operation)
    (hSubset : ∀ x, M.1.mem x smallDomain → M.1.mem x bigDomain)
    (hRelationAgree : ∀ y x, M.1.mem y smallDomain → M.1.mem x smallDomain →
      (InternalRelation M.1 smallRelation y x ↔ InternalRelation M.1 bigRelation y x))
    (hPredecessorClosed : ∀ x y, M.1.mem x smallDomain → M.1.mem y bigDomain →
      InternalRelation M.1 bigRelation y x → M.1.mem y smallDomain) :
    ∃ smallGraph, IsGraphRestriction M.1 bigGraph smallDomain smallGraph ∧
      IsModelRelativeRecursionSolution M smallDomain smallRelation smallGraph params operation := by
  obtain ⟨smallGraph, hRestriction⟩ :=
    zfcModel_restrictGraph M bigGraph smallDomain
  rcases hBig with ⟨hBigFunction, hBigEquation⟩
  have hSmallFunction : IsFunctionGraphOn M.1 smallDomain smallGraph := by
    refine ⟨?_, ?_, ?_⟩
    · intro entry hEntry
      rcases (hRestriction entry).mp hEntry with
        ⟨_, x, y, hPair, hxSmall⟩
      exact ⟨x, y, hxSmall, hPair⟩
    · intro x hxSmall
      obtain ⟨y, entry, hEntry, hPair⟩ :=
        hBigFunction.2.1 x (hSubset x hxSmall)
      refine ⟨y, entry, ?_, hPair⟩
      exact (hRestriction entry).mpr ⟨hEntry, x, y, hPair, hxSmall⟩
    · intro x y z entry₁ entry₂ hEntry₁ hEntry₂ hPair₁ hPair₂
      exact hBigFunction.2.2 x y z entry₁ entry₂
        ((hRestriction entry₁).mp hEntry₁).1
        ((hRestriction entry₂).mp hEntry₂).1 hPair₁ hPair₂
  refine ⟨smallGraph, hRestriction, hSmallFunction, ?_⟩
  intro x hxSmall
  have hxBig := hSubset x hxSmall
  obtain ⟨predecessors, restricted, value, entry, hPredBig, hRestrictedBig,
    hEntryBig, hPair, hOperation⟩ := hBigEquation x hxBig
  have hPredSmall : ∀ y, M.1.mem y predecessors ↔
      M.1.mem y smallDomain ∧ InternalRelation M.1 smallRelation y x := by
    intro y
    rw [hPredBig y]
    constructor
    · rintro ⟨hyBig, hRelBig⟩
      have hySmall := hPredecessorClosed x y hxSmall hyBig hRelBig
      exact ⟨hySmall, (hRelationAgree y x hySmall hxSmall).mpr hRelBig⟩
    · rintro ⟨hySmall, hRelSmall⟩
      exact ⟨hSubset y hySmall, (hRelationAgree y x hySmall hxSmall).mp hRelSmall⟩
  have hRestrictedSmall :
      IsGraphRestriction M.1 smallGraph predecessors restricted := by
    intro graphEntry
    have hBigRestriction := hRestrictedBig graphEntry
    constructor
    · intro hEntry
      rcases hBigRestriction.mp hEntry with ⟨hBigEntry, u, v, hUV, huPred⟩
      have huSmall := (hPredSmall u).mp huPred |>.1
      refine ⟨(hRestriction graphEntry).mpr ⟨hBigEntry, u, v, hUV, huSmall⟩,
        u, v, hUV, huPred⟩
    · rintro ⟨hSmallEntry, u, v, hUV, huPred⟩
      exact hBigRestriction.mpr
        ⟨(hRestriction graphEntry).mp hSmallEntry |>.1, u, v, hUV, huPred⟩
  have hSmallEntry : M.1.mem entry smallGraph :=
    (hRestriction entry).mpr ⟨hEntryBig, x, value, hPair, hxSmall⟩
  exact ⟨predecessors, restricted, value, entry, hPredSmall, hRestrictedSmall,
    hSmallEntry, hPair, hOperation⟩

end Papers.DixmierSpectra260926319v2.Helpers.ModelRelativeRecursionCoherence

end
