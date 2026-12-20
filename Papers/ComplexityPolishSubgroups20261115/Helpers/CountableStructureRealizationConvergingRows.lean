module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.ConvergingSequencePointclass
public import Papers.ComplexityPolishSubgroups20261115.Helpers.NonarchSequence
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceRootRank

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem

open Set Filter Topology BorelHierarchy
open scoped Ordinal

variable {H : Type*} [NormedCommGroup H] (s : CofinalSystem) {α : CountableOrdinal}

/-- The actual top convergent-row stage, pulled back into the intrinsic
strict-before group, requires convergence only at the root. -/
theorem mem_nonarchRelativeConvergentStage_iff (hα : α.val ≠ 0) (x : s.NonarchBefore H α) :
    s.beforeProjection x ∈ s.stageCarrier α.val ↔
      ∃ y : H, Tendsto (s.nonarchRootRowHom hα x) atTop (𝓝 y) := by
  rw [s.mem_stage_top_iff_before_root (s.beforeProjection x) hα]
  have hbefore : s.beforeProjection x ∈ s.beforeCarrier α.val := by
    rw [← s.range_beforeProjection (G := H) (α := α) (γ := α)]
    exact ⟨x, rfl⟩
  exact and_iff_right hbefore

/-- The relative upper bound for the convergent-row stage inside the strict-before group. -/
theorem isPi_three_nonarchRelativeConvergentStage [CompleteSpace H] (hα : α.val ≠ 0) :
    IsPi (s.NonarchBefore H α) 3
      {x | s.beforeProjection x ∈ s.stageCarrier α.val} := by
  have h : {x : s.NonarchBefore H α | s.beforeProjection x ∈ s.stageCarrier α.val} =
      {x | ∃ y : H, Tendsto (s.nonarchRootRowHom hα x) atTop (𝓝 y)} := by
    exact Set.ext (s.mem_nonarchRelativeConvergentStage_iff hα)
  rw [h]
  exact isPi_three_convergent_sequence
    (fun n ↦ (continuous_apply n).comp (s.nonarchRootRowHom_continuous hα))

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem
