module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.LimitDifferenceSuccessorDensity
public import Papers.ComplexityPolishSubgroups20261115.Helpers.LimitDifferenceCofinalHyperplane

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.LimitDifference.CofinalAssembly

open Filter Set Topology
open scoped ENNReal Pointwise

attribute [local instance] AdditiveHilbertRangeWitness.instNormedAddCommGroup
  AdditiveHilbertRangeWitness.instNormedSpace AdditiveHilbertRangeWitness.instCompleteSpace
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

variable {limit : CountableOrdinal} (A : CofinalAssembly limit)

local instance : PolishSpace (Multiplicative A.Ambient) :=
  inferInstanceAs (PolishSpace A.Ambient)

/-- In the literal weighted assembly, the correction vectors are in the closed
hyperplane, satisfy the norm bound, and approximate each source vector in the
successor gauge. At every predecessor below the limit this yields equality of
the closures in that gauge. The canonical tower equality includes the limit. -/
theorem lim_rem_successor_density (hLim : Order.IsSuccLimit limit.val)
    (u : ∀ n, A.sourceBlock n) (hu : ∀ n, ‖u n‖ = 1)
    (hEarly : ∀ a : CountableOrdinal, a.val < limit.val →
      Tendsto (fun n ↦ A.smallVectorStagePoint a n (u n)) atTop
        (@nhds _ (A.stage a).topology 1))
    (f : ∀ n, StrongDual ℝ (A.sourceBlock n)) (hf : ∀ n, ‖f n‖ ≤ 1)
    (hEval : ∀ n, f n (u n) = 1) :
    (∀ a : CountableOrdinal, a.val < limit.val →
      letI := operatorStageUniformity A.operator A.operator_injective a
      letI := operatorStageTopology A.operator A.operator_injective a
      letI := (operatorStageFrechet A.operator A.operator_injective a).toIsUniformAddGroup
      letI := (operatorStageFrechet A.operator A.operator_injective a).toContinuousSMul
      letI := operatorStagePolish A.operator A.operator_injective a
      let S := operatorInStage A.operator A.operator_injective a
      let F := limitHyperplaneSeriesFunctional f hf
      let v (n : ℕ) := lp.single 1 n (u n)
      letI := operatorGaugeTopology S
      (∀ x : A.Domain,
        (∀ n, F (x - F x • v n) = 0 ∧ ‖x - F x • v n‖ ≤ 2 * ‖x‖) ∧
        Tendsto (fun n ↦ operatorIntoGauge S (x - F x • v n)) atTop
          (𝓝 (operatorIntoGauge S x))) ∧
      closure (range ((operatorIntoGauge S).comp F.ker.subtypeL)) =
        closure (range (operatorIntoGauge S))) ∧
    ∀ b : CountableOrdinal, b.val ≤ limit.val →
      soleckiStage (A.hyperplanePolishRange f hf) b = A.stage b := by
  let F := limitHyperplaneSeriesFunctional f hf
  let v (n : ℕ) : A.Domain := lp.single 1 n (u n)
  have hvNorm (n : ℕ) : ‖v n‖ ≤ 1 := by
    rw [show ‖v n‖ = ‖u n‖ from lp.norm_single (by norm_num) n (u n), hu n]
  have hvEval (n : ℕ) : F (v n) = 1 :=
    (limitHyperplaneSeriesFunctional_single f hf n (u n)).trans (hEval n)
  refine ⟨fun a ha ↦ ?_, A.lim_lem_towers hLim u hu hEarly f hf hEval⟩
  exact operatorStage_hyperplane_corrected_dense A.operator A.operator_injective limit hLim
    F (norm_limitHyperplaneSeriesFunctional_le f hf) v hvNorm hvEval
    (fun b hb ↦ A.tendsto_operatorInStage_of_smallVectorStagePoint u b (hEarly b hb)) a ha

end Papers.ComplexityPolishSubgroups20261115.LimitDifference.CofinalAssembly
