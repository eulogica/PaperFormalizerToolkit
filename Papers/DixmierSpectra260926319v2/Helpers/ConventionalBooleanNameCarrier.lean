module

public import Papers.DixmierSpectra260926319v2.Helpers.BooleanNameHierarchyCoherence

/-!
# The name class obtained from conventionally indexed predecessor-union stages

At an internal ordinal α, form the predecessor union from a recursion graph on α itself. These
stages have the conventional indexing Dα, rather than the stored function-stage indexing Cα.
Their union over internal ordinals has exactly the hereditary function-name carrier.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Helpers.ConventionalBooleanNameCarrier

open Papers.DixmierSpectra260926319v2.ModelTheory
open Papers.DixmierSpectra260926319v2.ForcingSemantics
open Papers.DixmierSpectra260926319v2.Helpers.HereditaryBooleanNames
open Papers.DixmierSpectra260926319v2.Helpers.BooleanNameHierarchyRecursion
open Papers.DixmierSpectra260926319v2.Helpers.BooleanNameHierarchyCoverage
open Papers.DixmierSpectra260926319v2.Helpers.ConventionalBooleanNameStages
open Papers.DixmierSpectra260926319v2.Helpers.BooleanNameHierarchyCoherence
open Papers.DixmierSpectra260926319v2.Helpers.JechModelRelativeRecursion
open Toolkit.Foundations.SetTheory.CorazzaForcing
open Toolkit.Foundations.SetTheory.ModelInternalRecursion

variable (M : ZFCModel) {B : Type*} [BooleanAlgebra B]
variable (A : MCompleteBooleanAlgebra M B)

/-- Pairing and Union construct the successor of any represented set. -/
theorem zfcModel_successor (index : M.1.Carrier) :
    ∃ successor, M.1.IsSuccessor index successor := by
  obtain ⟨singleton, hSingleton⟩ := M.2.pairing index index
  obtain ⟨pair, hPair⟩ := M.2.pairing index singleton
  obtain ⟨successor, hSuccessor⟩ := M.2.union pair
  refine ⟨successor, fun y ↦ ?_⟩
  constructor
  · intro hy
    obtain ⟨z, hz, hyz⟩ := (hSuccessor y).mp hy
    rcases (hPair z).mp hz with rfl | rfl
    · exact Or.inl hyz
    · exact Or.inr (Or.elim ((hSingleton y).mp hyz) id id)
  · rintro (hy | rfl)
    · exact (hSuccessor y).mpr ⟨index, (hPair index).mpr (Or.inl rfl), hy⟩
    · exact (hSuccessor y).mpr ⟨singleton, (hPair singleton).mpr (Or.inr rfl),
        (hSingleton y).mpr (Or.inl rfl)⟩

/-- The represented successor of a von Neumann ordinal is again an ordinal. -/
theorem membershipOrdinal_successor (index successor : M.1.Carrier)
    (hOrdinal : IsMembershipOrdinal M.1 index)
    (hSuccessor : M.1.IsSuccessor index successor) : IsMembershipOrdinal M.1 successor := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy
    rcases (hSuccessor x).mp hx with hx | rfl
    · exact (hSuccessor y).mpr (Or.inl (hOrdinal.1 x hx y hy))
    · exact (hSuccessor y).mpr (Or.inl hy)
  · intro x hx
    rcases (hSuccessor x).mp hx with hx | rfl
    · exact hOrdinal.2.1 x hx
    · exact hOrdinal.1
  · intro x hx y hy
    rcases (hSuccessor x).mp hx with hx | rfl
    · rcases (hSuccessor y).mp hy with hy | rfl
      · exact hOrdinal.2.2 x hx y hy
      · exact Or.inr (Or.inl hx)
    · rcases (hSuccessor y).mp hy with hy | rfl
      · exact Or.inr (Or.inr hy)
      · exact Or.inl rfl

/-- A predecessor union exists even at the upper endpoint of a graph's domain. -/
theorem zfcModel_hierarchyPredecessorDomain (indices graph index : M.1.Carrier)
    (hFunction : IsFunctionGraphOn M.1 indices graph) :
    ∃! before, IsHierarchyPredecessorDomain M indices graph index before := by
  obtain ⟨restricted, hRestricted⟩ := zfcModel_restrictGraph M graph index
  obtain ⟨before, hBefore, _⟩ := zfcModel_priorNameDomain M restricted
  have hSpec : IsHierarchyPredecessorDomain M indices graph index before := by
    intro name
    constructor
    · intro hn
      obtain ⟨entry, prior, stage, he, hp, hName⟩ := (hBefore name).mp hn
      obtain ⟨heGraph, x, y, hPair, hx⟩ := (hRestricted entry).mp he
      have hCoordinates := NameRankFormula.zfcModel_kuratowskiPair_injective M hPair hp
      have hPriorIndex : M.1.mem prior index := hCoordinates.1 ▸ hx
      obtain ⟨q, v, hq, hqv⟩ := hFunction.1 entry heGraph
      have hDomainCoordinates := NameRankFormula.zfcModel_kuratowskiPair_injective M hqv hp
      have hPriorDomain : M.1.mem prior indices := hDomainCoordinates.1 ▸ hq
      exact ⟨prior, stage, entry, hPriorDomain, hPriorIndex, heGraph, hp, hName⟩
    · rintro ⟨prior, stage, entry, _, hPrior, he, hp, hName⟩
      exact (hBefore name).mpr
        ⟨entry, prior, stage, (hRestricted entry).mpr ⟨he, prior, stage, hp, hPrior⟩, hp, hName⟩
  exact ⟨before, hSpec,
    fun other hOther ↦ predecessorDomain_unique M indices graph index other before hOther hSpec⟩

/-- Membership in Dα, computed from a represented function-stage recursion on α itself. -/
def IsConventionalHierarchyNameCode (name : M.1.Carrier) : Prop :=
  ∃ index relation graph before,
    IsMembershipOrdinal M.1 index ∧ IsMembershipRelationCode M.1 index relation ∧
      IsModelRelativeRecursionSolution M index relation graph ![A.carrierCode]
        hierarchyStepOperation ∧
      IsHierarchyPredecessorDomain M index graph index before ∧ M.1.mem name before

/-- A conventional predecessor-union member lies in one stored function stage. -/
theorem conventionalName_isHierarchyName {name : M.1.Carrier}
    (hName : IsConventionalHierarchyNameCode M A name) : IsHierarchyBooleanNameCode M A name := by
  obtain ⟨index, relation, graph, before, hOrdinal, hMembership, hSolution, hBefore, hName⟩ := hName
  obtain ⟨prior, stage, entry, hPrior, _, he, hp, hn⟩ := (hBefore name).mp hName
  exact ⟨index, relation, graph, prior, stage, entry, hOrdinal, hMembership, hSolution,
    hPrior, he, hp, hn⟩

/-- A stored function-stage member lies in the conventionally indexed successor stage. -/
theorem hierarchyName_isConventionalName {name : M.1.Carrier}
    (hName : IsHierarchyBooleanNameCode M A name) : IsConventionalHierarchyNameCode M A name := by
  obtain ⟨indices, relation, graph, index, stage, entry, hOrdinal, hMembership, hSolution,
    hIndex, he, hp, hn⟩ := hName
  obtain ⟨successor, hSuccessor⟩ := zfcModel_successor M index
  have hIndexOrdinal : IsMembershipOrdinal M.1 index := by
    refine ⟨hOrdinal.2.1 index hIndex, ?_, ?_⟩
    · intro x hx
      exact hOrdinal.2.1 x (hOrdinal.1 index hIndex x hx)
    · intro x hx y hy
      exact hOrdinal.2.2 x (hOrdinal.1 index hIndex x hx)
        y (hOrdinal.1 index hIndex y hy)
  have hSuccessorOrdinal := membershipOrdinal_successor M index successor hIndexOrdinal hSuccessor
  have hSubset (x : M.1.Carrier) (hx : M.1.mem x successor) : M.1.mem x indices := by
    rcases (hSuccessor x).mp hx with hx | rfl
    · exact hOrdinal.1 index hIndex x hx
    · exact hIndex
  obtain ⟨smallRelation, hSmallMembership, _⟩ :=
    zfcModel_membershipRelationCode_withRelationOn M successor
  obtain ⟨smallGraph, hRestricted⟩ := zfcModel_restrictGraph M graph successor
  have hSmallSolution := booleanNameHierarchy_restrict_solution M A
    successor indices smallRelation relation graph smallGraph hSubset hSuccessorOrdinal.1
      hSmallMembership hMembership hRestricted hSolution
  obtain ⟨before, hBefore, _⟩ :=
    zfcModel_hierarchyPredecessorDomain M successor smallGraph successor hSmallSolution.1
  have hIndexSuccessor := (hSuccessor index).mpr (Or.inr rfl)
  have hSmallEntry := (hRestricted entry).mpr ⟨he, index, stage, hp, hIndexSuccessor⟩
  exact ⟨successor, smallRelation, smallGraph, before, hSuccessorOrdinal, hSmallMembership,
    hSmallSolution, hBefore,
    (hBefore name).mpr ⟨index, stage, entry, hIndexSuccessor, hIndexSuccessor,
      hSmallEntry, hp, hn⟩⟩

/-- The indexing shift preserves the entire name class. -/
theorem conventionalName_iff_hierarchyName (name : M.1.Carrier) :
    IsConventionalHierarchyNameCode M A name ↔ IsHierarchyBooleanNameCode M A name :=
  ⟨conventionalName_isHierarchyName M A, hierarchyName_isConventionalName M A⟩

/-- Hereditary function names are exactly the names in the conventionally indexed stages. -/
theorem conventionalName_iff_hereditaryName (name : M.1.Carrier) :
    IsConventionalHierarchyNameCode M A name ↔ IsHereditaryBooleanNameCode M A name :=
  (conventionalName_iff_hierarchyName M A name).trans (hierarchyName_iff_hereditaryName M A name)

end Papers.DixmierSpectra260926319v2.Helpers.ConventionalBooleanNameCarrier

end
