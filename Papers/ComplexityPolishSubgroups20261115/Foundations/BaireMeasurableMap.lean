module

public import Mathlib.Topology.Baire.BaireMeasurable

/-!
# Baire measurable maps

The definition is Kechris, Classical Descriptive Set Theory (Springer, 1995), Definition 8.37:
preimages of open sets have the property of Baire. This implements the definition rather than
assuming any theorem about such maps. In particular, automatic continuity is not asserted here.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set

/-- A map is Baire measurable if the preimage of every open set has the property of Baire. -/
def BaireMeasurableMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) : Prop :=
  ∀ U : Set Y, IsOpen U → BaireMeasurableSet (f ⁻¹' U)

/-- Every Borel measurable map is Baire measurable. -/
theorem baireMeasurableMap_of_measurable {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace X] [BorelSpace Y] {f : X → Y} (hf : Measurable f) :
    BaireMeasurableMap f := by
  intro U hU
  exact (hU.measurableSet.preimage hf).baireMeasurableSet

#check BaireMeasurableMap
#check baireMeasurableMap_of_measurable
#print axioms baireMeasurableMap_of_measurable

end Papers.ComplexityPolishSubgroups20261115
