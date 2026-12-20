module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceInteriorInsertionConvergenceObstruction
public import Papers.ComplexityPolishSubgroups20261115.Helpers.ConvergingSequencePointclass

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups

open Filter Set Topology BorelHierarchy

/-- The exact third multiplicative complexity of the manuscript's
convergent sequence subgroup, under its nondiscreteness hypothesis. -/
theorem convergent_rows_exact_pi_three {G : Type*} [Group G] [MetricSpace G]
    [IsTopologicalGroup G] [CompleteSpace G] (h : ¬ DiscreteTopology G) :
    IsPi (ℕ → G) 3 {r | ∃ a, Tendsto r atTop (𝓝 a)} ∧
      ¬ IsSigma (ℕ → G) 3 {r | ∃ a, Tendsto r atTop (𝓝 a)} :=
  ⟨isPi_three_convergent_sequence (fun n ↦ continuous_apply n),
    not_isSigma_three_convergent_rows h⟩

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups
