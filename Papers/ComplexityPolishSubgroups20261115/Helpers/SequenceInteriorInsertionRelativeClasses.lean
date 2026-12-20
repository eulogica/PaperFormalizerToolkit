module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceInteriorInsertionConvergenceClass
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceInteriorInsertionSummable
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceInteriorStagePointclass

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem

open Filter Set Topology BorelHierarchy

variable (s : CofinalSystem) {H : Type*} [NormedCommGroup H] {α γ : CountableOrdinal}

/-- The genuine relative Borel complexity of the stage at any positive
rank, in the source's intrinsic strictly preceding topology. -/
theorem stageCarrier_exact_pi_three_in_before [CompleteSpace H]
    (hND : ¬ DiscreteTopology H) (hγ : 0 < γ.val) (hγα : γ.val ≤ α.val) :
    @IsPi (s.beforeSubgroup (G := H) (α := α) γ.val) s.beforeProjectiveTopology 3
      {x | x.val ∈ s.stageCarrier γ.val} ∧
      ¬ @IsSigma (s.beforeSubgroup (G := H) (α := α) γ.val) s.beforeProjectiveTopology 3
        {x | x.val ∈ s.stageCarrier γ.val} := by
  let : TopologicalSpace (s.beforeSubgroup (G := H) (α := α) γ.val) :=
    s.beforeProjectiveTopology
  constructor
  · have h := (s.isPi_three_stageCarrier_in_beforeProjective (G := H) (α := α) (γ := γ)).preimage
      (s.continuous_beforeToProjective (G := H) (α := α) (γ := γ))
    exact h
  · intro hSigma
    obtain ⟨u, hu⟩ := s.exists_node_level hγα
    have hEq : s.isolatedInteriorRow (H := H) hγ u hu ⁻¹'
        {x : s.beforeSubgroup (G := H) (α := α) γ.val | x.val ∈ s.stageCarrier γ.val} =
          {r : ℕ → H | ∃ a, Tendsto r atTop (𝓝 a)} := by
      ext r
      exact s.isolatedInteriorRow_mem_stageCarrier_iff hγ u hu r
    apply not_isSigma_three_convergent_rows hND
    rw [← hEq]
    exact hSigma.preimage (s.continuous_isolatedInteriorRow hγ u hu)

/-- In the difference-class branch of the realization proof, the actual
summable subgroup at height gamma+1 is not third additive in P_<gamma. -/
theorem not_isSigma_three_successor_summableCarrier_in_before
    (hND : ¬ DiscreteTopology H) (hγ : 0 < γ.val) (hα : γ.succ.val ≠ 0) (L : GroupNorm H) :
    ¬ @IsSigma (s.beforeSubgroup (G := H) (α := γ.succ) γ.val)
      s.beforeProjectiveTopology 3 {x | x.val ∈ s.summableCarrier (extendedLength L) hα} := by
  let : TopologicalSpace (s.beforeSubgroup (G := H) (α := γ.succ) γ.val) :=
    s.beforeProjectiveTopology
  intro hSigma
  have hEq : s.successorRootChildInsertion (H := H) hγ hα 0 ⁻¹'
      {x : s.beforeSubgroup (G := H) (α := γ.succ) γ.val |
        x.val ∈ s.summableCarrier (extendedLength L) hα} =
      {r : ℕ → H | ∃ a, Tendsto r atTop (𝓝 a)} := by
    ext r
    exact s.successorRootChildInsertion_mem_summableCarrier_iff hγ hα 0 r L
  apply not_isSigma_three_convergent_rows hND
  rw [← hEq]
  exact hSigma.preimage (s.continuous_successorRootChildInsertion hγ hα 0)

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem
