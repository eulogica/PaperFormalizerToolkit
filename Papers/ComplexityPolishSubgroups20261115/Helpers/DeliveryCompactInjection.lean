module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.CompactDenseBiorthogonalOperator

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Function TopologicalSpace

/-- The fixed-target proof uses the closed span of a nonclosed range, so both
Banach spaces in this application are infinite dimensional. The compact
injection is the actual locally constructed biorthogonal operator. -/
-- @node: lem:dense-compact-injection-into-target
lemma dense_compact_injection_of_infiniteDimensional
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SeparableSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [SeparableSpace F]
    (hE : ¬ FiniteDimensional ℝ E) (hF : ¬ FiniteDimensional ℝ F) :
    ∃ T : E →L[ℝ] F, IsCompactOperator T ∧ Injective T ∧ DenseRange T :=
  CompactDenseEmbedding.exists_compact_injective_denseRange hE hF

end Papers.ComplexityPolishSubgroups20261115
