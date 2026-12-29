module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Spaces that embed in standard Borel spaces

A measurable space with a measurable embedding into a standard Borel space is a standard Borel
space.
-/

@[expose] public section

namespace Toolkit.Foundations.Operator.UnitaryCocycles

/-- [A measurable space that is isomorphic to a standard Borel space](hyp:e) [is a standard Borel
space](goal). -/
theorem standardBorelSpace_of_measurableEquiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] (e : X ≃ᵐ Y) : StandardBorelSpace X := by
  let _ := upgradeStandardBorel Y
  let τ : TopologicalSpace X := TopologicalSpace.induced e inferInstance
  let h : X ≃ₜ Y := e.toEquiv.toHomeomorphOfIsInducing ⟨rfl⟩
  exact ⟨τ, e.measurableEmbedding.borelSpace h.isInducing, h.isClosedEmbedding.polishSpace⟩

/-- [A measurable space with a measurable embedding into a standard Borel space](hyp:hf) [is a
standard Borel space](goal). -/
theorem standardBorelSpace_of_measurableEmbedding {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y] {f : X → Y} (hf : MeasurableEmbedding f) :
    StandardBorelSpace X :=
  have := hf.measurableSet_range.standardBorel
  standardBorelSpace_of_measurableEquiv hf.equivRange

end Toolkit.Foundations.Operator.UnitaryCocycles
