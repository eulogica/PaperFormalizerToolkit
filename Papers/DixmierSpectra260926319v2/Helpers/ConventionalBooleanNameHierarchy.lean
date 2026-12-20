module

public import Papers.DixmierSpectra260926319v2.Helpers.ConventionalBooleanNameCarrier

/-!
# Coherent conventional Boolean-name stages

Each internal ordinal has a unique represented predecessor-union stage. Those stages satisfy
the conventional empty, full-function successor and limit-union clauses, and their name class
is the one compared with hereditary function names in the preceding module.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Helpers.ConventionalBooleanNameHierarchy

open Papers.DixmierSpectra260926319v2.ModelTheory
open Papers.DixmierSpectra260926319v2.ForcingSemantics
open Papers.DixmierSpectra260926319v2.Helpers.HereditaryBooleanNames
open Papers.DixmierSpectra260926319v2.Helpers.BooleanNameHierarchyRecursion
open Papers.DixmierSpectra260926319v2.Helpers.ConventionalBooleanNameStages
open Papers.DixmierSpectra260926319v2.Helpers.BooleanNameHierarchyCoherence
open Papers.DixmierSpectra260926319v2.Helpers.ConventionalBooleanNameCarrier
open Papers.DixmierSpectra260926319v2.Helpers.JechModelRelativeRecursion
open Toolkit.Foundations.SetTheory.CorazzaForcing
open Toolkit.Foundations.SetTheory.ModelInternalRecursion

variable (M : ZFCModel) {B : Type*} [BooleanAlgebra B]
variable (A : MCompleteBooleanAlgebra M B)

/-- A member of an internal von Neumann ordinal is an internal von Neumann ordinal. -/
theorem membershipOrdinal_member (index member : M.1.Carrier)
    (hOrdinal : IsMembershipOrdinal M.1 index) (hMember : M.1.mem member index) :
    IsMembershipOrdinal M.1 member := by
  refine ⟨hOrdinal.2.1 member hMember, ?_, ?_⟩
  · intro x hx
    exact hOrdinal.2.1 x (hOrdinal.1 member hMember x hx)
  · intro x hx y hy
    exact hOrdinal.2.2 x (hOrdinal.1 member hMember x hx)
      y (hOrdinal.1 member hMember y hy)

/-- Predecessor unions agree at any covered index, including the small domain's endpoint. -/
theorem predecessorDomains_agree_on_covered_index
    (small large smallGraph largeGraph index left right : M.1.Carrier)
    (hSubset : ∀ x, M.1.mem x small → M.1.mem x large)
    (hCovered : ∀ x, M.1.mem x index → M.1.mem x small)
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
    have hPrior := hCovered prior hLt
    exact (hLeft name).mpr ⟨prior, stage, entry, hPrior, hLt,
      (hRestricted entry).mpr ⟨he, prior, stage, hp, hPrior⟩, hp, hn⟩

/-- The conventional stage Dα, obtained from a stored-stage recursion on α itself. -/
def IsConventionalStageCode (index stage : M.1.Carrier) : Prop :=
  IsMembershipOrdinal M.1 index ∧ ∃ relation graph,
    IsMembershipRelationCode M.1 index relation ∧
      IsModelRelativeRecursionSolution M index relation graph ![A.carrierCode]
        hierarchyStepOperation ∧ IsHierarchyPredecessorDomain M index graph index stage

/-- The conventional stage does not depend on relation codes or recursion-graph choices. -/
theorem conventionalStage_unique (index left right : M.1.Carrier)
    (hLeft : IsConventionalStageCode M A index left)
    (hRight : IsConventionalStageCode M A index right) : left = right := by
  obtain ⟨hOrdinal, leftRelation, leftGraph, hLeftMembership, hLeftSolution, hLeftPred⟩ := hLeft
  obtain ⟨_, rightRelation, rightGraph, hRightMembership, hRightSolution, hRightPred⟩ := hRight
  have hRestricted := booleanNameHierarchies_agree_on_initial_domain M A
    index index leftRelation rightRelation leftGraph rightGraph (fun _ hx ↦ hx)
      hOrdinal.1 hLeftMembership hRightMembership hLeftSolution hRightSolution
  exact predecessorDomains_agree_on_covered_index M index index leftGraph rightGraph index
    left right (fun _ hx ↦ hx) (fun _ hx ↦ hx) hRestricted hLeftPred hRightPred

/-- Every internal ordinal has exactly one conventional stage represented in the model. -/
theorem zfcModel_conventionalStage (index : M.1.Carrier)
    (hOrdinal : IsMembershipOrdinal M.1 index) :
    ∃! stage, IsConventionalStageCode M A index stage := by
  obtain ⟨relation, hMembership, _, _, graph, hSolution, _⟩ :=
    zfcModel_booleanNameHierarchy_recursion M A index
  obtain ⟨stage, hStage, _⟩ := zfcModel_hierarchyPredecessorDomain M index graph index hSolution.1
  have hCode : IsConventionalStageCode M A index stage :=
    ⟨hOrdinal, relation, graph, hMembership, hSolution, hStage⟩
  exact ⟨stage, hCode,
    fun other hOther ↦ conventionalStage_unique M A index other stage hOther hCode⟩

/-- Inclusion between ordinal indices gives inclusion between their conventional stages. -/
theorem conventionalStage_mono (small large left right : M.1.Carrier)
    (hSubset : ∀ x, M.1.mem x small → M.1.mem x large)
    (hLeft : IsConventionalStageCode M A small left)
    (hRight : IsConventionalStageCode M A large right) :
    ∀ name, M.1.mem name left → M.1.mem name right := by
  obtain ⟨hOrdinal, smallRelation, smallGraph, hSmallMembership, hSmallSolution, hLeftPred⟩ := hLeft
  obtain ⟨_, largeRelation, largeGraph, hLargeMembership, hLargeSolution, hRightPred⟩ := hRight
  have hRestricted := booleanNameHierarchies_agree_on_initial_domain M A
    small large smallRelation largeRelation smallGraph largeGraph hSubset hOrdinal.1
      hSmallMembership hLargeMembership hSmallSolution hLargeSolution
  intro name hName
  obtain ⟨prior, stage, entry, hPrior, hLt, he, hp, hn⟩ := (hLeftPred name).mp hName
  exact (hRightPred name).mpr ⟨prior, stage, entry, hSubset prior hPrior, hSubset prior hLt,
    ((hRestricted entry).mp he).1, hp, hn⟩

/-- The conventional stage at the empty ordinal is empty. -/
theorem conventionalStage_zero (zero stage : M.1.Carrier)
    (hZero : M.1.IsEmptySet zero) (hStage : IsConventionalStageCode M A zero stage) :
    M.1.IsEmptySet stage := by
  obtain ⟨_, _, graph, _, _, hPred⟩ := hStage
  exact predecessorDomain_zero M zero graph zero stage hZero hPred

/-- At a successor ordinal, form all Boolean-valued functions on subsets of the previous stage. -/
theorem conventionalStage_successor (index successor before next : M.1.Carrier)
    (hSuccessor : M.1.IsSuccessor index successor)
    (hBefore : IsConventionalStageCode M A index before)
    (hNext : IsConventionalStageCode M A successor next) :
    IsBooleanFunctionStage M A before next := by
  obtain ⟨hOrdinal, smallRelation, smallGraph, hSmallMembership, hSmallSolution, hSmallPred⟩ :=
    hBefore
  obtain ⟨hNextOrdinal, largeRelation, largeGraph, hLargeMembership, hLargeSolution,
    hNextPred⟩ := hNext
  have hSubset (x : M.1.Carrier) (hx : M.1.mem x index) : M.1.mem x successor :=
    (hSuccessor x).mpr (Or.inl hx)
  have hIndex := (hSuccessor index).mpr (Or.inr rfl)
  obtain ⟨stage, entry, he, hp⟩ := hLargeSolution.1.2.1 index hIndex
  obtain ⟨bigBefore, hBigBefore, hStage⟩ := booleanNameHierarchy_value_equation M A
    successor largeRelation largeGraph index stage entry hLargeMembership hLargeSolution
      hIndex he hp
  have hRestricted := booleanNameHierarchies_agree_on_initial_domain M A
    index successor smallRelation largeRelation smallGraph largeGraph hSubset hOrdinal.1
      hSmallMembership hLargeMembership hSmallSolution hLargeSolution
  have hBeforeEq := predecessorDomains_agree_on_covered_index M
    index successor smallGraph largeGraph index before bigBefore hSubset (fun _ hx ↦ hx)
      hRestricted hSmallPred hBigBefore
  have hNextEq := predecessorDomain_successor_eq_stage M A
    successor largeRelation largeGraph index successor stage entry next hNextOrdinal
      hLargeMembership hLargeSolution hIndex he hp hSuccessor hNextPred
  rw [hBeforeEq, hNextEq]
  exact hStage

/-- At an ordinal with no greatest predecessor, the conventional stage is the union of all
earlier conventional stages. This equation also holds at zero. -/
theorem conventionalStage_limit (limit stage : M.1.Carrier)
    (hStage : IsConventionalStageCode M A limit stage)
    (hLimit : ∀ prior, M.1.mem prior limit →
      ∃ later, M.1.mem later limit ∧ M.1.mem prior later) :
    ∀ name, M.1.mem name stage ↔ ∃ prior earlier,
      M.1.mem prior limit ∧ IsConventionalStageCode M A prior earlier ∧ M.1.mem name earlier := by
  obtain ⟨hOrdinal, relation, graph, hMembership, hSolution, hPred⟩ := hStage
  intro name
  constructor
  · intro hName
    obtain ⟨prior, value, entry, _, hPrior, he, hp, hn⟩ := (hPred name).mp hName
    obtain ⟨later, hLater, hLt⟩ := hLimit prior hPrior
    have hLaterOrdinal := membershipOrdinal_member M limit later hOrdinal hLater
    have hSubset (x : M.1.Carrier) (hx : M.1.mem x later) : M.1.mem x limit :=
      hOrdinal.1 later hLater x hx
    obtain ⟨smallRelation, hSmallMembership, _⟩ :=
      zfcModel_membershipRelationCode_withRelationOn M later
    obtain ⟨smallGraph, hRestricted⟩ := zfcModel_restrictGraph M graph later
    have hSmallSolution := booleanNameHierarchy_restrict_solution M A
      later limit smallRelation relation graph smallGraph hSubset hLaterOrdinal.1
        hSmallMembership hMembership hRestricted hSolution
    obtain ⟨earlier, hEarlier, _⟩ :=
      zfcModel_hierarchyPredecessorDomain M later smallGraph later hSmallSolution.1
    have hEntry := (hRestricted entry).mpr ⟨he, prior, value, hp, hLt⟩
    exact ⟨later, earlier, hLater,
      ⟨hLaterOrdinal, smallRelation, smallGraph, hSmallMembership, hSmallSolution, hEarlier⟩,
      (hEarlier name).mpr ⟨prior, value, entry, hLt, hLt, hEntry, hp, hn⟩⟩
  · rintro ⟨prior, earlier, hPrior, hEarlier, hName⟩
    exact conventionalStage_mono M A prior limit earlier stage
      (fun x hx ↦ hOrdinal.1 prior hPrior x hx) hEarlier
      ⟨hOrdinal, relation, graph, hMembership, hSolution, hPred⟩ name hName

/-- The name predicate is exactly membership in one of these unique conventional stages. -/
theorem conventionalName_iff_exists_stage (name : M.1.Carrier) :
    IsConventionalHierarchyNameCode M A name ↔
      ∃ index stage, IsConventionalStageCode M A index stage ∧ M.1.mem name stage := by
  constructor
  · rintro ⟨index, relation, graph, stage, hOrdinal, hMembership, hSolution, hPred, hName⟩
    exact ⟨index, stage, ⟨hOrdinal, relation, graph, hMembership, hSolution, hPred⟩, hName⟩
  · rintro ⟨index, stage, ⟨hOrdinal, relation, graph, hMembership, hSolution, hPred⟩, hName⟩
    exact ⟨index, relation, graph, stage, hOrdinal, hMembership, hSolution, hPred, hName⟩

end Papers.DixmierSpectra260926319v2.Helpers.ConventionalBooleanNameHierarchy

end
