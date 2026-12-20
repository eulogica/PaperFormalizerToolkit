module

public import Papers.ComplexityPolishSubgroups20261115.Literature.OstrovskiiPublishedInput

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open TopologicalSpace

/-- The 1987 result cited at `add:eq:ostrov`, obtained from its published
2023 restatement by the local agreement of the two derived-set recursions. -/
-- @node: thm:ostrovskii-derived-order
theorem OstrovskiiDerivedOrder {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SeparableSpace E] :
    OstrovskiiAdjacentStageStatement E := by
  intro h a
  obtain ⟨Γ, hProper, hFull⟩ := Literature.ostrovskii_published_restatement h a
  exact ⟨Γ, by simpa only [Ostrovskii2023.derivedStage_eq_transfinite] using hProper,
    by simpa only [Ostrovskii2023.derivedStage_eq_transfinite] using hFull⟩

end Papers.ComplexityPolishSubgroups20261115
