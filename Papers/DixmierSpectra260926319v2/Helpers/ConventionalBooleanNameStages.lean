module

public import Papers.DixmierSpectra260926319v2.Helpers.BooleanNameHierarchyCoverage

/-!
# Conventional stage clauses for the internal Boolean-name hierarchy

The recursion stores function stages Cα. Their predecessor unions Dα satisfy the conventional
empty, successor and limit clauses. The results below compare these represented sets directly.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Helpers.ConventionalBooleanNameStages

open Papers.DixmierSpectra260926319v2.ModelTheory
open Papers.DixmierSpectra260926319v2.ForcingSemantics
open Papers.DixmierSpectra260926319v2.Helpers.HereditaryBooleanNames
open Papers.DixmierSpectra260926319v2.Helpers.BooleanNameHierarchyRecursion
open Papers.DixmierSpectra260926319v2.Helpers.JechModelRelativeRecursion
open Toolkit.Foundations.SetTheory.CorazzaForcing
open Toolkit.Foundations.SetTheory.ModelInternalRecursion

variable (M : ZFCModel) {B : Type*} [BooleanAlgebra B]
variable (A : MCompleteBooleanAlgebra M B)

theorem predecessorDomain_unique (indices graph index left right : M.1.Carrier)
    (hLeft : IsHierarchyPredecessorDomain M indices graph index left)
    (hRight : IsHierarchyPredecessorDomain M indices graph index right) : left = right :=
  M.2.extensionality left right (fun name ↦ (hLeft name).trans (hRight name).symm)

/-- The predecessor union at an empty index is empty. -/
theorem predecessorDomain_zero (indices graph zero before : M.1.Carrier)
    (hZero : M.1.IsEmptySet zero)
    (hBefore : IsHierarchyPredecessorDomain M indices graph zero before) :
    M.1.IsEmptySet before := by
  intro name hName
  obtain ⟨prior, _, _, _, hPrior, _⟩ := (hBefore name).mp hName
  exact hZero prior hPrior

/-- Transitivity of the larger index makes predecessor unions monotone. -/
theorem predecessorDomain_mono (indices graph earlier later left right : M.1.Carrier)
    (hLater : IsTransitiveMembershipSet M.1 later) (hLt : M.1.mem earlier later)
    (hLeft : IsHierarchyPredecessorDomain M indices graph earlier left)
    (hRight : IsHierarchyPredecessorDomain M indices graph later right) :
    ∀ name, M.1.mem name left → M.1.mem name right := by
  intro name hName
  obtain ⟨prior, stage, entry, hIndex, hPrior, he, hp, hn⟩ := (hLeft name).mp hName
  exact (hRight name).mpr
    ⟨prior, stage, entry, hIndex, hLater earlier hLt prior hPrior, he, hp, hn⟩

/-- A stored function stage is included in every later stored stage. -/
theorem booleanNameHierarchy_stage_mono
    (indices relation graph earlier later left right leftEntry rightEntry : M.1.Carrier)
    (hOrdinal : IsMembershipOrdinal M.1 indices)
    (hMembership : IsMembershipRelationCode M.1 indices relation)
    (hSolution : IsModelRelativeRecursionSolution M indices relation graph ![A.carrierCode]
      hierarchyStepOperation)
    (hEarlier : M.1.mem earlier indices) (hLater : M.1.mem later indices)
    (hLt : M.1.mem earlier later)
    (hLeftEntry : M.1.mem leftEntry graph) (hRightEntry : M.1.mem rightEntry graph)
    (hLeftPair : IsKuratowskiPair M.1 earlier left leftEntry)
    (hRightPair : IsKuratowskiPair M.1 later right rightEntry) :
    ∀ name, M.1.mem name left → M.1.mem name right := by
  obtain ⟨beforeLeft, hBeforeLeft, hLeftStage⟩ := booleanNameHierarchy_value_equation M A
    indices relation graph earlier left leftEntry hMembership hSolution
      hEarlier hLeftEntry hLeftPair
  obtain ⟨beforeRight, hBeforeRight, hRightStage⟩ := booleanNameHierarchy_value_equation M A
    indices relation graph later right rightEntry hMembership hSolution
      hLater hRightEntry hRightPair
  intro name hName
  obtain ⟨hFunction, hEntries⟩ := (hLeftStage name).mp hName
  apply (hRightStage name).mpr
  refine ⟨hFunction, fun entry he ↦ ?_⟩
  obtain ⟨child, coefficient, hPair, hChild, hCoefficient⟩ := hEntries entry he
  exact ⟨child, coefficient, hPair,
    predecessorDomain_mono M indices graph earlier later beforeLeft beforeRight
      (hOrdinal.2.1 later hLater) hLt hBeforeLeft hBeforeRight child hChild, hCoefficient⟩

/-- At the successor of α, the predecessor union is exactly the stored stage Cα. -/
theorem predecessorDomain_successor_eq_stage
    (indices relation graph index successor stage entry before : M.1.Carrier)
    (hOrdinal : IsMembershipOrdinal M.1 indices)
    (hMembership : IsMembershipRelationCode M.1 indices relation)
    (hSolution : IsModelRelativeRecursionSolution M indices relation graph ![A.carrierCode]
      hierarchyStepOperation)
    (hIndex : M.1.mem index indices) (hEntry : M.1.mem entry graph)
    (hPair : IsKuratowskiPair M.1 index stage entry)
    (hSuccessor : M.1.IsSuccessor index successor)
    (hBefore : IsHierarchyPredecessorDomain M indices graph successor before) : before = stage := by
  apply M.2.extensionality
  intro name
  constructor
  · intro hName
    obtain ⟨prior, priorStage, priorEntry, hPriorIndex, hPrior, he, hp, hn⟩ :=
      (hBefore name).mp hName
    rcases (hSuccessor prior).mp hPrior with hLt | rfl
    · exact booleanNameHierarchy_stage_mono M A indices relation graph prior index
        priorStage stage priorEntry entry hOrdinal hMembership hSolution
          hPriorIndex hIndex hLt he hEntry hp hPair name hn
    · have hStageEq := hSolution.1.2.2 prior priorStage stage priorEntry entry
        he hEntry hp hPair
      exact hStageEq ▸ hn
  · intro hName
    exact (hBefore name).mpr ⟨index, stage, entry, hIndex,
      (hSuccessor index).mpr (Or.inr rfl), hEntry, hPair, hName⟩

/-- The predecessor unions satisfy the source's full successor function-stage clause. -/
theorem predecessorDomain_successor_isFunctionStage
    (indices relation graph index successor stage entry before next : M.1.Carrier)
    (hOrdinal : IsMembershipOrdinal M.1 indices)
    (hMembership : IsMembershipRelationCode M.1 indices relation)
    (hSolution : IsModelRelativeRecursionSolution M indices relation graph ![A.carrierCode]
      hierarchyStepOperation)
    (hIndex : M.1.mem index indices) (hEntry : M.1.mem entry graph)
    (hPair : IsKuratowskiPair M.1 index stage entry)
    (hSuccessor : M.1.IsSuccessor index successor)
    (hBefore : IsHierarchyPredecessorDomain M indices graph index before)
    (hNext : IsHierarchyPredecessorDomain M indices graph successor next) :
    IsBooleanFunctionStage M A before next := by
  obtain ⟨actualBefore, hActual, hStage⟩ := booleanNameHierarchy_value_equation M A
    indices relation graph index stage entry hMembership hSolution hIndex hEntry hPair
  have hBeforeEq := predecessorDomain_unique M indices graph index actualBefore before
    hActual hBefore
  have hNextEq := predecessorDomain_successor_eq_stage M A indices relation graph index
    successor stage entry next hOrdinal hMembership hSolution hIndex hEntry hPair hSuccessor hNext
  rw [hBeforeEq] at hStage
  rw [hNextEq]
  exact hStage

/-- At an index with no greatest predecessor, the predecessor union is the union of its
earlier predecessor unions. The empty index also satisfies this equation. -/
theorem predecessorDomain_limit
    (indices relation graph limit before : M.1.Carrier)
    (hOrdinal : IsMembershipOrdinal M.1 indices)
    (hMembership : IsMembershipRelationCode M.1 indices relation)
    (hSolution : IsModelRelativeRecursionSolution M indices relation graph ![A.carrierCode]
      hierarchyStepOperation)
    (hIndex : M.1.mem limit indices)
    (hLimit : ∀ prior, M.1.mem prior limit →
      ∃ later, M.1.mem later limit ∧ M.1.mem prior later)
    (hBefore : IsHierarchyPredecessorDomain M indices graph limit before) :
    ∀ name, M.1.mem name before ↔ ∃ prior earlier,
      M.1.mem prior limit ∧ IsHierarchyPredecessorDomain M indices graph prior earlier ∧
        M.1.mem name earlier := by
  intro name
  constructor
  · intro hName
    obtain ⟨prior, stage, entry, hPriorIndex, hPriorLimit, he, hp, hn⟩ :=
      (hBefore name).mp hName
    obtain ⟨later, hLaterLimit, hLt⟩ := hLimit prior hPriorLimit
    have hLaterIndex := hOrdinal.1 limit hIndex later hLaterLimit
    obtain ⟨laterStage, laterEntry, hLaterEntry, hLaterPair⟩ :=
      hSolution.1.2.1 later hLaterIndex
    obtain ⟨earlier, hEarlier, _⟩ := booleanNameHierarchy_value_equation M A
      indices relation graph later laterStage laterEntry hMembership hSolution
        hLaterIndex hLaterEntry hLaterPair
    exact ⟨later, earlier, hLaterLimit, hEarlier,
      (hEarlier name).mpr ⟨prior, stage, entry, hPriorIndex, hLt, he, hp, hn⟩⟩
  · rintro ⟨prior, earlier, hPriorLimit, hEarlier, hName⟩
    exact predecessorDomain_mono M indices graph prior limit earlier before
      (hOrdinal.2.1 limit hIndex) hPriorLimit hEarlier hBefore name hName

end Papers.DixmierSpectra260926319v2.Helpers.ConventionalBooleanNameStages

end
