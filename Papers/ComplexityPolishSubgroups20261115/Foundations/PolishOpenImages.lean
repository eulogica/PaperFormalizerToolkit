module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.PolishGDeltaSubspace

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Function TopologicalSpace

/-- A continuous open image of a complete separable metric space is Gδ in
any metric space in which the image is embedded densely. -/
theorem isGDelta_range_of_continuous_open_surjection
    {X Y Z : Type*} [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
    [TopologicalSpace Y] [MetricSpace Z] {f : X → Y} (hf : Continuous f)
    (hof : IsOpenMap f) (hs : Surjective f) {g : Y → Z} (hg : Topology.IsInducing g)
    (hd : DenseRange g) : IsGδ (Set.range g) :=
  Toolkit.Foundations.Topology.isGDelta_range_of_continuous_open_surjection hf hof hs hg hd

/-- A continuous open surjection from a Polish space onto a second-countable
metrizable space endows the latter's given topology with a complete metric. -/
theorem polishSpace_of_continuous_open_surjection {X Y : Type*}
    [TopologicalSpace X] [PolishSpace X] [TopologicalSpace Y] [MetrizableSpace Y]
    [SecondCountableTopology Y] {f : X → Y} (hf : Continuous f) (hof : IsOpenMap f)
    (hs : Surjective f) : PolishSpace Y :=
  Toolkit.Foundations.Topology.polishSpace_of_continuous_open_surjection hf hof hs

end Papers.ComplexityPolishSubgroups20261115
