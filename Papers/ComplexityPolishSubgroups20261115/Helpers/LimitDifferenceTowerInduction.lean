module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.LimitDifferenceHyperplaneSuccessor
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiIntermediateSubgroups

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.LimitDifference

open Filter Set Topology TopologicalSpace SequenceGroups
open scoped Ordinal

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [AddCommGroup H] [Module ℝ H] [TopologicalSpace H] [IsTopologicalAddGroup H]
  [ContinuousSMul ℝ H]

/-- The small directions give density of the hyperplane range in the original
ambient space if the unrestricted range is dense there. -/
theorem denseRange_hyperplane_of_small_directions
    (R : E →L[ℝ] H) (hDense : DenseRange R) (f : E →L[ℝ] ℝ)
    (hf : ‖f‖ ≤ 1) (v : ℕ → E) (hvNorm : ∀ n, ‖v n‖ ≤ 1)
    (hvEval : ∀ n, f (v n) = 1)
    (hv : Tendsto (fun n ↦ R (v n)) atTop (𝓝 0)) :
    DenseRange (R.comp f.ker.subtypeL) := by
  have hSubset : range R ⊆ closure (range (R.comp f.ker.subtypeL)) := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨hBound, hT⟩ := limitHyperplaneCorrection R f hf v hvNorm hvEval hv x
    apply mem_closure_of_tendsto hT
    exact Eventually.of_forall fun n ↦ ⟨⟨x - f x • v n, (hBound n).1⟩, rfl⟩
  intro z
  exact closure_minimal hSubset isClosed_closure (hDense z)

section OrdinalInduction

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]

/-- Equal first stages in the common predecessors propagate equality through
the canonical tower, including the endpoint when it is a limit. -/
theorem soleckiStage_eq_of_intermediate_first_eq
    (N A : PolishSubgroup G) (limit : CountableOrdinal)
    (hZero : closure (N.subgroup : Set G) = closure (A.subgroup : Set G))
    (hNext : ∀ a : CountableOrdinal, a.val < limit.val →
      (e : soleckiStage N a = soleckiStage A a) →
      firstInIntermediate N (soleckiStage A a) (e ▸ soleckiStage_contains N a) =
        firstInIntermediate A (soleckiStage A a) (soleckiStage_contains A a))
    (γ : CountableOrdinal) (hγ : γ.val ≤ limit.val) :
    soleckiStage N γ = soleckiStage A γ := by
  refine (@Ordinal.limitRecOn
    (fun ξ : Ordinal.{0} ↦ ∀ (hξ : ξ < ω₁), ξ ≤ limit.val →
      soleckiStage N ⟨ξ, hξ⟩ = soleckiStage A ⟨ξ, hξ⟩)
    γ.val ?_ ?_ ?_) γ.property hγ
  · intro hCount _
    apply PolishSubgroup.eq_of_subgroup_eq
    rw [soleckiStage_zero_subgroup, soleckiStage_zero_subgroup]
    exact SetLike.coe_injective hZero
  · intro a ih hCount hBound
    let prev : CountableOrdinal := ⟨a, (lt_add_one a).trans hCount⟩
    have ha : prev.val < limit.val := (lt_add_one a).trans_le hBound
    have e : soleckiStage N prev = soleckiStage A prev := ih prev.property ha.le
    apply PolishSubgroup.eq_of_subgroup_eq
    change (soleckiStage N prev.succ).subgroup = (soleckiStage A prev.succ).subgroup
    rw [soleckiStage_succ_subgroup_eq_firstInIntermediate N prev (soleckiStage_contains N prev),
      soleckiStage_succ_subgroup_eq_firstInIntermediate A prev (soleckiStage_contains A prev),
      firstInIntermediate_congr N _ _ e (soleckiStage_contains N prev)
        (e ▸ soleckiStage_contains N prev)]
    exact hNext prev ha e
  · intro a hLim ih hCount hBound
    let current : CountableOrdinal := ⟨a, hCount⟩
    have hne : a ≠ 0 := fun h₀ ↦ Ordinal.not_isSuccLimit_zero (h₀ ▸ hLim)
    apply PolishSubgroup.eq_of_subgroup_eq
    rw [soleckiStage_limit_stage N current hLim, soleckiStage_limit_stage A current hLim,
      PolishSubgroup.intersection_subgroup, PolishSubgroup.intersection_subgroup]
    congr 1
    funext n
    have hn := chosenCofinalSystem.childLevel_lt current hne n
    exact congrArg PolishSubgroup.subgroup
      (ih _ hn (chosenCofinalSystem.childLevel current n).property (hn.le.trans hBound))

end OrdinalInduction

end Papers.ComplexityPolishSubgroups20261115.LimitDifference
