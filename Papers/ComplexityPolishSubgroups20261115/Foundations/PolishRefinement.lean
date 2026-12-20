module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Same-Borel Polish refinement for a genuine measurable map

This is the source 609--620 topology-refinement step after choosing a Polish realization.
It reuses actual Mathlib theorems, with no literature axiom. The countable-basis construction
is supplied by Measurable.exists_continuous, and actual Borel equality follows independently.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.PotentialComplexity

universe u v

/-- A genuine Borel map between Polish spaces is continuous for a finer Polish source
topology inducing exactly the original Borel structure. -/
-- @node: helper:polish-refinement-measurable-continuous
theorem exists_polish_refinement_making_measurable_continuous
    {X : Type u} {Y : Type v} [tX : TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] [tY : TopologicalSpace Y] [PolishSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {f : X → Y} (hf : Measurable f) :
    ∃ t' : TopologicalSpace X,
      t' ≤ tX ∧ @PolishSpace X t' ∧ @borel X t' = @borel X tX ∧
        @Continuous X Y t' tY f := by
  obtain ⟨t', hle, hcont, hpolish⟩ := hf.exists_continuous
  refine ⟨t', hle, hpolish, ?_, hcont⟩
  exact MeasureTheory.borel_eq_borel_of_le hpolish inferInstance hle

set_option pp.explicit true in
#print exists_polish_refinement_making_measurable_continuous
#print axioms exists_polish_refinement_making_measurable_continuous

end Papers.ComplexityPolishSubgroups20261115.PotentialComplexity
