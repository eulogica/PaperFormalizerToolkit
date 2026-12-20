module

public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115.Literature

universe u v

/-- Proposition corresponding to Gao, Invariant Descriptive Set Theory
(2009), Theorem 4.4.6, p. 113. The measurable structure on the domain of the
action is given, and the action and underlying carrier stay the same. -/
def Gao446Statement : Prop :=
  ∀ (G : Type u) (Y : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [PolishSpace G] [MeasurableSpace G] [BorelSpace G] [mY : MeasurableSpace Y]
    [StandardBorelSpace Y] [MulAction G Y],
    Measurable (fun p : G × Y ↦ p.1 • p.2) →
    ∃ τ : TopologicalSpace Y, @PolishSpace Y τ ∧ @borel Y τ = mY ∧
      @ContinuousSMul G Y _ _ τ

end Papers.ComplexityPolishSubgroups20261115.Literature
