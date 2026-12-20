module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.PolishSubgroup
public import Papers.ComplexityPolishSubgroups20261115.Foundations.AutomaticContinuityStatement
public import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# From the exact automatic-continuity input to intrinsic subgroup continuity

These are transparent conditional bridge lemmas. Their parameter is the full independently
verified Kechris9.10 proposition, not the desired subgroup/intersection result. No instance of
that proposition is proved or assumed in this module; source registration remains separate.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open TopologicalSpace Function

universe u

namespace PolishSubgroup

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]

/-- Conditional bridge from published automatic continuity to the actual intrinsic-to-ambient
subgroup inclusion. The external statement parameter remains explicit. -/
theorem continuous_inclusion_of_automaticContinuity
    (automatic : Literature.Kechris910Statement.{u, u}) (H : PolishSubgroup G) :
    @Continuous H.subgroup G H.topology inferInstance (fun x ↦ (x : G)) := by
  let : TopologicalSpace H.subgroup := H.topology
  let : PolishSpace H.subgroup := H.polish
  let : IsTopologicalGroup H.subgroup := H.topologicalGroup
  let : MeasurableSpace H.subgroup := borel H.subgroup
  let : BorelSpace H.subgroup := ⟨rfl⟩
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  exact automatic H.subgroup G H.subgroup.subtype
    (baireMeasurableMap_of_measurable H.measurable_inclusion)

/-- Conditional bridge for the actual homomorphism between two included intrinsic subgroups. -/
theorem continuous_subgroup_inclusion_of_automaticContinuity
    (automatic : Literature.Kechris910Statement.{u, u}) {H K : PolishSubgroup G}
    (h : H.subgroup ≤ K.subgroup) :
    @Continuous H.subgroup K.subgroup H.topology K.topology (inclusion h) := by
  let : TopologicalSpace H.subgroup := H.topology
  let : PolishSpace H.subgroup := H.polish
  let : IsTopologicalGroup H.subgroup := H.topologicalGroup
  let : TopologicalSpace K.subgroup := K.topology
  let : PolishSpace K.subgroup := K.polish
  let : IsTopologicalGroup K.subgroup := K.topologicalGroup
  let : MeasurableSpace H.subgroup := borel H.subgroup
  let : BorelSpace H.subgroup := ⟨rfl⟩
  let : MeasurableSpace K.subgroup := borel K.subgroup
  let : BorelSpace K.subgroup := ⟨rfl⟩
  exact automatic H.subgroup K.subgroup (inclusion h)
    (baireMeasurableMap_of_measurable (measurable_subgroup_inclusion h))

#check continuous_inclusion_of_automaticContinuity
#check continuous_subgroup_inclusion_of_automaticContinuity
#print axioms continuous_inclusion_of_automaticContinuity
#print axioms continuous_subgroup_inclusion_of_automaticContinuity

end PolishSubgroup

end Papers.ComplexityPolishSubgroups20261115
