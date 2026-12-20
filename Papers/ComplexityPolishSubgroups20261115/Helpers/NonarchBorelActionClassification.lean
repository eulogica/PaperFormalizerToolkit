module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.NonarchActionClassification
public import Papers.ComplexityPolishSubgroups20261115.Literature.CountableStructurePublishedInputs

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115.CountableStructures.NonarchAction

universe u v

/-- Every Borel action of a non-Archimedean Polish group is classifiable by countable
structures on the given Borel space. This is the unnumbered assertion in the realization
paragraph of Theorem 7.7. -/
theorem countableStructuresClassifiability_of_nonarchimedean_borel_action
    {G : Type u} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G] [PolishSpace G]
    [MeasurableSpace G] [BorelSpace G]
    {X : Type v} [MeasurableSpace X] [StandardBorelSpace X] [MulAction G X]
    (hAction : Measurable (fun p : G × X ↦ p.1 • p.2)) :
    CountableStructuresClassifiability (fun x y : X ↦ ∃ g : G, g • x = y) := by
  obtain ⟨t, hPolish, hBorel, hContinuous⟩ := Literature.gaoPolishBorelAction G X hAction
  let _ : TopologicalSpace X := t
  let _ : PolishSpace X := hPolish
  let _ : BorelSpace X := ⟨hBorel.symm⟩
  let _ : ContinuousSMul G X := hContinuous
  exact countableStructuresClassifiability_of_nonarchimedean_action (G := G)

end Papers.ComplexityPolishSubgroups20261115.CountableStructures.NonarchAction
