module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.LimitDifferenceActualTowers

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.LimitDifference

open Filter Set Topology TopologicalSpace

section FiniteGauge

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [AddCommGroup H] [Module ℝ H] [UniformSpace H] [IsUniformAddGroup H] [T1Space H]
  [ContinuousSMul ℝ H]

/-- The corrected vectors converge in the original finite gauge and the two source
ranges have the same closure there. The range of the restricted map is viewed
in that very gauge, not in the topology of the ambient Fréchet space. -/
theorem operatorGauge_hyperplane_corrected_dense
    (R : E →L[ℝ] H) (f : E →L[ℝ] ℝ) (hf : ‖f‖ ≤ 1) (v : ℕ → E)
    (hvNorm : ∀ n, ‖v n‖ ≤ 1) (hvEval : ∀ n, f (v n) = 1)
    (hv : letI := operatorGaugeTopology R
      Tendsto (fun n ↦ operatorIntoGauge R (v n)) atTop (𝓝 0)) :
    letI := operatorGaugeTopology R
    (∀ x : E,
      (∀ n, f (x - f x • v n) = 0 ∧ ‖x - f x • v n‖ ≤ 2 * ‖x‖) ∧
      Tendsto (fun n ↦ operatorIntoGauge R (x - f x • v n)) atTop
        (𝓝 (operatorIntoGauge R x))) ∧
    closure (range ((operatorIntoGauge R).comp f.ker.subtypeL)) =
      closure (range (operatorIntoGauge R)) := by
  let := operatorGaugeNormedAddCommGroup R
  let := operatorGaugeNormedSpace R
  let := operatorGaugeTopology R
  have hCorrection (x : E) :=
    limitHyperplaneCorrection (operatorIntoGauge R) f hf v hvNorm hvEval hv x
  refine ⟨hCorrection, le_antisymm (closure_mono ?_) ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨x.val, rfl⟩
  · apply closure_minimal _ isClosed_closure
    rintro _ ⟨x, rfl⟩
    obtain ⟨hBound, hT⟩ := hCorrection x
    apply mem_closure_of_tendsto hT
    exact Eventually.of_forall fun n ↦ ⟨⟨x - f x • v n, (hBound n).1⟩, rfl⟩

end FiniteGauge

section Successor

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [SeparableSpace E]
  [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] [ContinuousSMul ℝ X]
  [LocallyConvexSpace ℝ X] [IsTopologicalGroup (Multiplicative X)]
  [PolishSpace (Multiplicative X)]

/-- At every predecessor below the limit, pass from convergence in its actual
successor stage to convergence and equality of the two closures in the finite
gauge built in the predecessor. -/
theorem operatorStage_hyperplane_corrected_dense
    (R : E →L[ℝ] X) (hR : Function.Injective R) (limit : CountableOrdinal)
    (hLim : Order.IsSuccLimit limit.val)
    (f : E →L[ℝ] ℝ) (hf : ‖f‖ ≤ 1) (v : ℕ → E)
    (hvNorm : ∀ n, ‖v n‖ ≤ 1) (hvEval : ∀ n, f (v n) = 1)
    (hSmall : ∀ a : CountableOrdinal, a.val < limit.val →
      letI := operatorStageTopology R hR a
      Tendsto (fun n ↦ operatorInStage R hR a (v n)) atTop (𝓝 0))
    (a : CountableOrdinal) (ha : a.val < limit.val) :
    letI := operatorStageUniformity R hR a
    letI := operatorStageTopology R hR a
    letI := (operatorStageFrechet R hR a).toIsUniformAddGroup
    letI := (operatorStageFrechet R hR a).toContinuousSMul
    letI := operatorStagePolish R hR a
    let S := operatorInStage R hR a
    letI := operatorGaugeTopology S
    (∀ x : E,
      (∀ n, f (x - f x • v n) = 0 ∧ ‖x - f x • v n‖ ≤ 2 * ‖x‖) ∧
      Tendsto (fun n ↦ operatorIntoGauge S (x - f x • v n)) atTop
        (𝓝 (operatorIntoGauge S x))) ∧
    closure (range ((operatorIntoGauge S).comp f.ker.subtypeL)) =
      closure (range (operatorIntoGauge S)) := by
  let := operatorStageUniformity R hR a
  let := operatorStageTopology R hR a
  let := (operatorStageFrechet R hR a).toIsUniformAddGroup
  let := (operatorStageFrechet R hR a).toContinuousSMul
  let := operatorStagePolish R hR a
  have hSucc : a.succ.val < limit.val := hLim.succ_lt ha
  exact operatorGauge_hyperplane_corrected_dense (operatorInStage R hR a) f hf v hvNorm
    hvEval (tendsto_operatorIntoGauge_of_stageSucc R hR a v (hSmall a.succ hSucc))

end Successor

end Papers.ComplexityPolishSubgroups20261115.LimitDifference
