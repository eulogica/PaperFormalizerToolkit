module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.NonarchSequence

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem

open Set Filter Topology

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [DiscreteTopology G] [Countable G]
  {H : Type*} [NormedCommGroup H] [CompleteSpace H] [SecondCountableTopology H]
  (s : CofinalSystem) {α : CountableOrdinal} (hα : α.val ≠ 0)
  (eH : H ≃* (PNat → G)) (heInv : Continuous eH.symm)

/-- The actual non-Archimedean subgroup is contained in the final
strict-before group, without a convergence requirement on its root row. -/
theorem nonarchStage_subgroup_le_final_before :
    (s.nonarchStage hα eH heInv).subgroup ≤ s.beforeSubgroup α.val := by
  intro x hx
  change x ∈ range (s.graphProjection hα eH) at hx
  rw [s.graphProjection_range] at hx
  exact (s.mem_beforeSubgroup x α.val).2 hx.1

/-- Every summable root row has eventually trivial first column. This gives
the literal subgroup sandwich used in the non-Archimedean realization. -/
theorem summableRoot_subgroup_le_nonarchStage (he : Continuous eH) :
    (s.summableRootPolishSubgroup (G := H) hα).subgroup ≤
      (s.nonarchStage hα eH heInv).subgroup := by
  intro x hx
  change x ∈ ((s.summableRootPolishSubgroup (G := H) hα).subgroup : Set (s.Ambient α H)) at hx
  rw [s.summableRootPolishSubgroup_carrier] at hx
  change x ∈ range (s.graphProjection hα eH)
  rw [s.graphProjection_range, range_nonarchSigmaRowHomInto]
  refine ⟨s.stageCarrier_subset_before α.val hx.1, ?_⟩
  have hRow : s.rootRow x hα ∈ range (l1RowHom H) := by
    rw [l1RowHom_range]
    exact hx.2
  obtain ⟨w, hw⟩ := hRow
  have hlim : Tendsto (s.rootRow x hα) atTop (𝓝 (1 : H)) := hw ▸ l1Row_tendsto_one H w
  have hc : Continuous (fun y : H ↦ eH y 1) := (continuous_apply 1).comp he
  have hn : Tendsto (fun n ↦ eH (s.rootRow x hα n) 1) atTop (𝓝 (1 : G)) := by
    simpa only [Function.comp_def, map_one, Pi.one_apply] using hc.continuousAt.tendsto.comp hlim
  exact hn.eventually ((isOpen_discrete ({1} : Set G)).mem_nhds (mem_singleton _))

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem
