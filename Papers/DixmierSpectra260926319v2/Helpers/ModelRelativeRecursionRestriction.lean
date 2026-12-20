module

public import Papers.DixmierSpectra260926319v2.Helpers.JechModelRelativeRecursion

/-!
# Restricting represented recursion solutions

Restricting a represented function graph to a predecessor-closed domain preserves its recursion
equations. This module proves the graph and equation comparisons; uniqueness remains supplied
by the separately named Jech recursion result.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Helpers.ModelRelativeRecursionRestriction

open Papers.DixmierSpectra260926319v2.ModelTheory
open Papers.DixmierSpectra260926319v2.ForcingSemantics
open Papers.DixmierSpectra260926319v2.Helpers.JechModelRelativeRecursion
open Toolkit.Foundations.SetTheory.ModelInternalRecursion

variable (M : ZFCModel)

/-- Restriction retains exact domain, totality and single-valuedness. -/
theorem functionGraphOn_restrict (small large graph restricted : M.1.Carrier)
    (hSubset : ∀ x, M.1.mem x small → M.1.mem x large)
    (hFunction : IsFunctionGraphOn M.1 large graph)
    (hRestricted : IsGraphRestriction M.1 graph small restricted) :
    IsFunctionGraphOn M.1 small restricted := by
  refine ⟨?_, ?_, ?_⟩
  · intro entry he
    obtain ⟨_, x, y, hp, hx⟩ := (hRestricted entry).mp he
    exact ⟨x, y, hx, hp⟩
  · intro x hx
    obtain ⟨y, entry, he, hp⟩ := hFunction.2.1 x (hSubset x hx)
    exact ⟨y, entry, (hRestricted entry).mpr ⟨he, x, y, hp, hx⟩, hp⟩
  · intro x y z first second hFirst hSecond hFirstPair hSecondPair
    exact hFunction.2.2 x y z first second ((hRestricted first).mp hFirst).1
      ((hRestricted second).mp hSecond).1 hFirstPair hSecondPair

/-- Restricting first to a containing domain does not change a later restriction. -/
theorem graphRestriction_within_restriction (graph small graphSmall domain restricted : M.1.Carrier)
    (hSmall : IsGraphRestriction M.1 graph small graphSmall)
    (hSubset : ∀ x, M.1.mem x domain → M.1.mem x small)
    (hRestricted : IsGraphRestriction M.1 graph domain restricted) :
    IsGraphRestriction M.1 graphSmall domain restricted := by
  intro entry
  constructor
  · intro he
    obtain ⟨hGraph, x, y, hp, hx⟩ := (hRestricted entry).mp he
    exact ⟨(hSmall entry).mpr ⟨hGraph, x, y, hp, hSubset x hx⟩, x, y, hp, hx⟩
  · rintro ⟨hGraphSmall, hDomain⟩
    exact (hRestricted entry).mpr ⟨((hSmall entry).mp hGraphSmall).1, hDomain⟩

/-- Only the relation on pairs of domain members enters the recursion equation. -/
theorem recursionSolution_change_relation {n : ℕ} (domain left right graph : M.1.Carrier)
    (params : Fin n → M.1.Carrier)
    (operation : MembershipLanguage.BoundedFormula Empty (n + 3))
    (hRelation : ∀ x y, M.1.mem x domain → M.1.mem y domain →
      (InternalRelation M.1 left x y ↔ InternalRelation M.1 right x y))
    (hSolution : IsModelRelativeRecursionSolution M domain left graph params operation) :
    IsModelRelativeRecursionSolution M domain right graph params operation := by
  refine ⟨hSolution.1, ?_⟩
  intro x hx
  obtain ⟨predecessors, restricted, value, entry, hPreds, hRestricted, he, hp, hOp⟩ :=
    hSolution.2 x hx
  refine ⟨predecessors, restricted, value, entry, ?_, hRestricted, he, hp, hOp⟩
  intro y
  exact (hPreds y).trans (and_congr_right (fun hy ↦ hRelation y x hy hx))

/-- A represented restriction is a solution on the smaller domain when predecessor sets agree. -/
theorem recursionSolution_restrict {n : ℕ}
    (small large smallRelation largeRelation graph restricted : M.1.Carrier)
    (params : Fin n → M.1.Carrier)
    (operation : MembershipLanguage.BoundedFormula Empty (n + 3))
    (hSubset : ∀ x, M.1.mem x small → M.1.mem x large)
    (hPredecessors : ∀ x, M.1.mem x small → ∀ y,
      (M.1.mem y large ∧ InternalRelation M.1 largeRelation y x) ↔
        (M.1.mem y small ∧ InternalRelation M.1 smallRelation y x))
    (hRestricted : IsGraphRestriction M.1 graph small restricted)
    (hSolution : IsModelRelativeRecursionSolution M large largeRelation graph params operation) :
    IsModelRelativeRecursionSolution M small smallRelation restricted params operation := by
  refine ⟨functionGraphOn_restrict M small large graph restricted hSubset hSolution.1 hRestricted,
    ?_⟩
  intro x hx
  obtain ⟨predecessors, previous, value, entry, hPreds, hPrevious, he, hp, hOp⟩ :=
    hSolution.2 x (hSubset x hx)
  have hSmallPreds (y : M.1.Carrier) : M.1.mem y predecessors ↔
      M.1.mem y small ∧ InternalRelation M.1 smallRelation y x :=
    (hPreds y).trans (hPredecessors x hx y)
  exact ⟨predecessors, previous, value, entry, hSmallPreds,
    graphRestriction_within_restriction M graph small restricted predecessors previous hRestricted
      (fun y hy ↦ ((hSmallPreds y).mp hy).1) hPrevious,
    (hRestricted entry).mpr ⟨he, x, value, hp, hx⟩, hp, hOp⟩

end Papers.DixmierSpectra260926319v2.Helpers.ModelRelativeRecursionRestriction

end
