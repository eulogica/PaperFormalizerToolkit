module

public import Papers.DixmierSpectra260926319v2.Helpers.ModelRelativeRecursionRestriction

/-!
# Comparing dependency recursion with a broader rank recursion

A rank recursion may supply more earlier values than an operation reads. After its previous-value
graph is restricted to the actual dependencies, its equation is exactly the dependency-recursion
equation. The separately named Jech theorem then gives independence of the chosen rank relation.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Helpers.DependencyPrunedRecursion

open Papers.DixmierSpectra260926319v2.ModelTheory
open Papers.DixmierSpectra260926319v2.ForcingSemantics
open Papers.DixmierSpectra260926319v2.Helpers.JechModelRelativeRecursion
open Papers.DixmierSpectra260926319v2.Helpers.ModelRelativeRecursionRestriction
open Toolkit.Foundations.SetTheory.ModelInternalRecursion

variable (M : ZFCModel)

/-- Composing two graph restrictions gives the restriction to the smaller contained domain. -/
theorem graphRestriction_compose_within
    (graph large previous small restricted : M.1.Carrier)
    (hLarge : IsGraphRestriction M.1 graph large previous)
    (hSmall : IsGraphRestriction M.1 previous small restricted)
    (hSubset : ∀ x, M.1.mem x small → M.1.mem x large) :
    IsGraphRestriction M.1 graph small restricted := by
  intro entry
  constructor
  · intro he
    obtain ⟨hPrevious, hInput⟩ := (hSmall entry).mp he
    exact ⟨((hLarge entry).mp hPrevious).1, hInput⟩
  · rintro ⟨hGraph, x, y, hp, hx⟩
    exact (hSmall entry).mpr
      ⟨(hLarge entry).mpr ⟨hGraph, x, y, hp, hSubset x hx⟩, x, y, hp, hx⟩

/-- A broader rank relation supplies earlier values; the operation reads only the represented
restriction to the actual dependency predecessors. All objects in the equation belong to M. -/
def IsDependencyPrunedRecursionSolution {n : ℕ}
    (domain dependencies ranks graph : M.1.Carrier) (params : Fin n → M.1.Carrier)
    (operation : MembershipLanguage.BoundedFormula Empty (n + 3)) : Prop :=
  IsFunctionGraphOn M.1 domain graph ∧ ∀ x, M.1.mem x domain →
    ∃ rankPredecessors rankPrevious predecessors previous value entry,
      (∀ y, M.1.mem y rankPredecessors ↔
        M.1.mem y domain ∧ InternalRelation M.1 ranks y x) ∧
      IsGraphRestriction M.1 graph rankPredecessors rankPrevious ∧
      (∀ y, M.1.mem y predecessors ↔
        M.1.mem y domain ∧ InternalRelation M.1 dependencies y x) ∧
      IsGraphRestriction M.1 rankPrevious predecessors previous ∧
      M.1.mem entry graph ∧ IsKuratowskiPair M.1 x value entry ∧
      OperationFormulaRealizes M.1 params operation x previous value

/-- Enlarging the rank relation does not change the recursion equation once irrelevant
earlier values are removed from its input graph. -/
theorem dependencyPrunedRecursion_iff_exact {n : ℕ}
    (domain dependencies ranks graph : M.1.Carrier) (params : Fin n → M.1.Carrier)
    (operation : MembershipLanguage.BoundedFormula Empty (n + 3))
    (hSubrelation : ∀ x y, M.1.mem x domain → M.1.mem y domain →
      InternalRelation M.1 dependencies x y → InternalRelation M.1 ranks x y) :
    IsDependencyPrunedRecursionSolution M domain dependencies ranks graph params operation ↔
      IsModelRelativeRecursionSolution M domain dependencies graph params operation := by
  constructor
  · rintro ⟨hFunction, hEquations⟩
    refine ⟨hFunction, ?_⟩
    intro x hx
    obtain ⟨rankPreds, rankPrevious, predecessors, previous, value, entry,
      hRankPreds, hRankPrevious, hPreds, hPrevious, he, hp, hOp⟩ := hEquations x hx
    have hSubset (y : M.1.Carrier) (hy : M.1.mem y predecessors) :
        M.1.mem y rankPreds := by
      obtain ⟨hyDomain, hyRel⟩ := (hPreds y).mp hy
      exact (hRankPreds y).mpr ⟨hyDomain, hSubrelation y x hyDomain hx hyRel⟩
    exact ⟨predecessors, previous, value, entry, hPreds,
      graphRestriction_compose_within M graph rankPreds rankPrevious predecessors previous
        hRankPrevious hPrevious hSubset, he, hp, hOp⟩
  · rintro ⟨hFunction, hEquations⟩
    refine ⟨hFunction, ?_⟩
    intro x hx
    obtain ⟨predecessors, previous, value, entry, hPreds, hPrevious, he, hp, hOp⟩ :=
      hEquations x hx
    obtain ⟨rankPreds, hRankPreds⟩ := zfcModel_predecessorSet M domain ranks x
    obtain ⟨rankPrevious, hRankPrevious⟩ := zfcModel_restrictGraph M graph rankPreds
    have hSubset (y : M.1.Carrier) (hy : M.1.mem y predecessors) :
        M.1.mem y rankPreds := by
      obtain ⟨hyDomain, hyRel⟩ := (hPreds y).mp hy
      exact (hRankPreds y).mpr ⟨hyDomain, hSubrelation y x hyDomain hx hyRel⟩
    exact ⟨rankPreds, rankPrevious, predecessors, previous, value, entry,
      hRankPreds, hRankPrevious, hPreds,
      graphRestriction_within_restriction M graph rankPreds rankPrevious predecessors previous
        hRankPrevious hSubset hPrevious, he, hp, hOp⟩

/-- All broader rank computations with the same actual dependencies have the same graph.
Existence and uniqueness are supplied by the existing named Jech recursion premise. -/
theorem dependencyPrunedRecursion_graphs_agree {n : ℕ}
    (domain dependencies leftRanks rightRanks leftGraph rightGraph : M.1.Carrier)
    (params : Fin n → M.1.Carrier)
    (operation : MembershipLanguage.BoundedFormula Empty (n + 3))
    (hOn : IsRelationCodeOn M.1 domain dependencies)
    (hWellFounded : IsInternallyWellFounded M.1 domain dependencies)
    (hOperation : IsTotalFunctionalOperationFormula M.1 params operation)
    (hLeftSubrelation : ∀ x y, M.1.mem x domain → M.1.mem y domain →
      InternalRelation M.1 dependencies x y → InternalRelation M.1 leftRanks x y)
    (hRightSubrelation : ∀ x y, M.1.mem x domain → M.1.mem y domain →
      InternalRelation M.1 dependencies x y → InternalRelation M.1 rightRanks x y)
    (hLeft : IsDependencyPrunedRecursionSolution M domain dependencies leftRanks leftGraph
      params operation)
    (hRight : IsDependencyPrunedRecursionSolution M domain dependencies rightRanks rightGraph
      params operation) : leftGraph = rightGraph := by
  have hLeftExact := (dependencyPrunedRecursion_iff_exact M domain dependencies leftRanks
    leftGraph params operation hLeftSubrelation).mp hLeft
  have hRightExact := (dependencyPrunedRecursion_iff_exact M domain dependencies rightRanks
    rightGraph params operation hRightSubrelation).mp hRight
  obtain ⟨canonical, _, hUnique⟩ := jech_ch6_theorem6_11_model_relative M domain dependencies
    params operation hOn hWellFounded hOperation
  exact (hUnique leftGraph hLeftExact).trans (hUnique rightGraph hRightExact).symm

end Papers.DixmierSpectra260926319v2.Helpers.DependencyPrunedRecursion

end
