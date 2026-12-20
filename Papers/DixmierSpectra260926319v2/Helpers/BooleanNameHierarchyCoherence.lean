module

public import Papers.DixmierSpectra260926319v2.Helpers.ModelRelativeRecursionRestriction
public import Papers.DixmierSpectra260926319v2.Helpers.ConventionalBooleanNameStages

/-!
# Coherence of represented Boolean-name hierarchies

An ordinal initial domain is closed under predecessors. Restricting a hierarchy solution gives
a solution there, and the named Jech recursion theorem identifies it with any other solution.
The same comparison identifies the conventional predecessor-union stages.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Helpers.BooleanNameHierarchyCoherence

open Papers.DixmierSpectra260926319v2.ModelTheory
open Papers.DixmierSpectra260926319v2.ForcingSemantics
open Papers.DixmierSpectra260926319v2.Helpers.BooleanNameHierarchyRecursion
open Papers.DixmierSpectra260926319v2.Helpers.JechModelRelativeRecursion
open Papers.DixmierSpectra260926319v2.Helpers.ModelRelativeRecursionRestriction
open Toolkit.Foundations.SetTheory.CorazzaForcing
open Toolkit.Foundations.SetTheory.ModelInternalRecursion

variable (M : ZFCModel) {B : Type*} [BooleanAlgebra B]
variable (A : MCompleteBooleanAlgebra M B)

/-- A hierarchy restricts to any transitive subdomain using any correct membership-relation code. -/
theorem booleanNameHierarchy_restrict_solution
    (small large smallRelation largeRelation graph restricted : M.1.Carrier)
    (hSubset : ∀ x, M.1.mem x small → M.1.mem x large)
    (hTransitive : IsTransitiveMembershipSet M.1 small)
    (hSmallMembership : IsMembershipRelationCode M.1 small smallRelation)
    (hLargeMembership : IsMembershipRelationCode M.1 large largeRelation)
    (hRestricted : IsGraphRestriction M.1 graph small restricted)
    (hSolution : IsModelRelativeRecursionSolution M large largeRelation graph ![A.carrierCode]
      hierarchyStepOperation) :
    IsModelRelativeRecursionSolution M small smallRelation restricted ![A.carrierCode]
      hierarchyStepOperation := by
  apply recursionSolution_restrict M small large smallRelation largeRelation graph restricted
    ![A.carrierCode] hierarchyStepOperation hSubset ?_ hRestricted hSolution
  intro x hx y
  have hxLarge := hSubset x hx
  constructor
  · rintro ⟨hyLarge, hRel⟩
    have hyx := (hLargeMembership y x hyLarge hxLarge).mp hRel
    have hySmall := hTransitive x hx y hyx
    exact ⟨hySmall, (hSmallMembership y x hySmall hx).mpr hyx⟩
  · rintro ⟨hySmall, hRel⟩
    exact ⟨hSubset y hySmall, (hLargeMembership y x (hSubset y hySmall) hxLarge).mpr
      ((hSmallMembership y x hySmall hx).mp hRel)⟩

/-- Jech's unique recursion graph makes independently represented hierarchies agree on a
transitive initial domain. The small relation code may have irrelevant entries outside it. -/
theorem booleanNameHierarchies_agree_on_initial_domain
    (small large smallRelation largeRelation smallGraph largeGraph : M.1.Carrier)
    (hSubset : ∀ x, M.1.mem x small → M.1.mem x large)
    (hTransitive : IsTransitiveMembershipSet M.1 small)
    (hSmallMembership : IsMembershipRelationCode M.1 small smallRelation)
    (hLargeMembership : IsMembershipRelationCode M.1 large largeRelation)
    (hSmallSolution : IsModelRelativeRecursionSolution M small smallRelation smallGraph
      ![A.carrierCode] hierarchyStepOperation)
    (hLargeSolution : IsModelRelativeRecursionSolution M large largeRelation largeGraph
      ![A.carrierCode] hierarchyStepOperation) :
    IsGraphRestriction M.1 largeGraph small smallGraph := by
  obtain ⟨cleanRelation, hCleanMembership, hOn⟩ :=
    zfcModel_membershipRelationCode_withRelationOn M small
  have hCleanSolution := recursionSolution_change_relation M small smallRelation cleanRelation
    smallGraph ![A.carrierCode] hierarchyStepOperation
      (fun x y hx hy ↦ (hSmallMembership x y hx hy).trans
        (hCleanMembership x y hx hy).symm) hSmallSolution
  obtain ⟨restricted, hRestricted⟩ := zfcModel_restrictGraph M largeGraph small
  have hRestrictedSolution := booleanNameHierarchy_restrict_solution M A
    small large cleanRelation largeRelation largeGraph restricted hSubset hTransitive
      hCleanMembership hLargeMembership hRestricted hLargeSolution
  obtain ⟨canonical, _, hUnique⟩ := jech_ch6_theorem6_11_model_relative M small cleanRelation
    ![A.carrierCode] hierarchyStepOperation hOn
      (zfcModel_membershipRelation_internallyWellFounded M small cleanRelation hCleanMembership)
      (hierarchyStepOperation_totalFunctional M A)
  have hGraphs : restricted = smallGraph :=
    (hUnique restricted hRestrictedSolution).trans (hUnique smallGraph hCleanSolution).symm
  exact hGraphs ▸ hRestricted

/-- The values read from a graph and its restriction agree wherever both lookups are supplied. -/
theorem hierarchyValues_agree_of_restriction
    (small large smallGraph largeGraph index left right leftEntry rightEntry : M.1.Carrier)
    (hLargeFunction : IsFunctionGraphOn M.1 large largeGraph)
    (hRestricted : IsGraphRestriction M.1 largeGraph small smallGraph)
    (hLeftEntry : M.1.mem leftEntry smallGraph)
    (hRightEntry : M.1.mem rightEntry largeGraph)
    (hLeftPair : IsKuratowskiPair M.1 index left leftEntry)
    (hRightPair : IsKuratowskiPair M.1 index right rightEntry) : left = right :=
  hLargeFunction.2.2 index left right leftEntry rightEntry
    ((hRestricted leftEntry).mp hLeftEntry).1 hRightEntry hLeftPair hRightPair

/-- Conventional predecessor-union stages agree after restricting the hierarchy graph. -/
theorem predecessorDomains_agree_of_restriction
    (small large smallGraph largeGraph index left right : M.1.Carrier)
    (hSubset : ∀ x, M.1.mem x small → M.1.mem x large)
    (hTransitive : IsTransitiveMembershipSet M.1 small) (hIndex : M.1.mem index small)
    (hRestricted : IsGraphRestriction M.1 largeGraph small smallGraph)
    (hLeft : IsHierarchyPredecessorDomain M small smallGraph index left)
    (hRight : IsHierarchyPredecessorDomain M large largeGraph index right) : left = right := by
  apply M.2.extensionality
  intro name
  constructor
  · intro hName
    obtain ⟨prior, stage, entry, hPrior, hLt, he, hp, hn⟩ := (hLeft name).mp hName
    exact (hRight name).mpr ⟨prior, stage, entry, hSubset prior hPrior, hLt,
      ((hRestricted entry).mp he).1, hp, hn⟩
  · intro hName
    obtain ⟨prior, stage, entry, _, hLt, he, hp, hn⟩ := (hRight name).mp hName
    have hPrior := hTransitive index hIndex prior hLt
    exact (hLeft name).mpr ⟨prior, stage, entry, hPrior, hLt,
      (hRestricted entry).mpr ⟨he, prior, stage, hp, hPrior⟩, hp, hn⟩

end Papers.DixmierSpectra260926319v2.Helpers.BooleanNameHierarchyCoherence

end
