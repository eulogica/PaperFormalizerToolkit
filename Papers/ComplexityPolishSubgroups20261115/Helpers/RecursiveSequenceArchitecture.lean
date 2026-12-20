module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.RecursiveSequencePolishSubgroups

/-!
# The named four-object recursive sequence architecture

This exported constructor is the actual ordered quadruple of the concrete P,
projective-before, summable-root and vanishing-variation-root PolishSubgroup data.
The projections below identify every component literally. All four intrinsic
metric/source-topology APIs are those of the verified imported constructions.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups

variable (G : Type*) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [PolishSpace G] (L : GroupNorm G) (h : CompatibleCompleteGroupNorm L)
  {α : CountableOrdinal} (hα : α.val ≠ 0) (γ : CountableOrdinal)

/-- The actual four constructed groups, with their exact intrinsic Polish data. -/
noncomputable def recursiveSequencePolishSubgroups :
    PolishSubgroup (chosenCofinalSystem.Ambient α G) ×
      PolishSubgroup (chosenCofinalSystem.Ambient α G) ×
        PolishSubgroup (chosenCofinalSystem.Ambient α G) ×
          PolishSubgroup (chosenCofinalSystem.Ambient α G) :=
  ⟨recursiveSequenceP G L h γ.val, recursiveSequencePBefore G L h γ,
    recursiveSequenceS G L h hα, recursiveSequenceD G L h hα⟩

theorem recursiveSequencePolishSubgroups_stage :
    (recursiveSequencePolishSubgroups G L h hα γ).1 =
      recursiveSequenceP G L h (α := α) γ.val := rfl

theorem recursiveSequencePolishSubgroups_before :
    (recursiveSequencePolishSubgroups G L h hα γ).2.1 =
      recursiveSequencePBefore G L h (α := α) γ := rfl

theorem recursiveSequencePolishSubgroups_summable :
    (recursiveSequencePolishSubgroups G L h hα γ).2.2.1 = recursiveSequenceS G L h hα := rfl

theorem recursiveSequencePolishSubgroups_variation :
    (recursiveSequencePolishSubgroups G L h hα γ).2.2.2 = recursiveSequenceD G L h hα := rfl

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups
