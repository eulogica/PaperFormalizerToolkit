module

public import Toolkit.Foundations.Topology.PolishOpenImage

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

/-- A Gδ subset of a Polish space is Polish in its inherited subtype topology. -/
theorem polishSpace_of_isGDelta {X : Type*} [TopologicalSpace X] [PolishSpace X]
    {A : Set X} (hA : IsGδ A) : PolishSpace A :=
  Toolkit.Foundations.Topology.polishSpace_of_isGDelta hA

end Papers.ComplexityPolishSubgroups20261115
