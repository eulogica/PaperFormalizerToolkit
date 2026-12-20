module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.LimitDifferenceActualTowers
public import Papers.ComplexityPolishSubgroups20261115.Helpers.LimitDifferenceSmallVectors
public import Papers.ComplexityPolishSubgroups20261115.Helpers.LimitHyperplaneFunctional

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.LimitDifference.CofinalAssembly

open Filter Topology
open scoped ENNReal

attribute [local instance] AdditiveHilbertRangeWitness.instNormedAddCommGroup
  AdditiveHilbertRangeWitness.instNormedSpace AdditiveHilbertRangeWitness.instCompleteSpace
local instance cofinalHyperplaneTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

variable {limit : CountableOrdinal} (A : CofinalAssembly limit)

local instance cofinalHyperplaneAmbientPolish : PolishSpace (Multiplicative A.Ambient) :=
  inferInstanceAs (PolishSpace A.Ambient)

/-- The compact operator on the literal closed hyperplane. -/
noncomputable def hyperplaneOperator
    (f : ∀ n, StrongDual ℝ (A.sourceBlock n)) (hf : ∀ n, ‖f n‖ ≤ 1) :
    (limitHyperplaneSeriesFunctional f hf).ker →L[ℝ] A.Ambient :=
  A.operator.comp (limitHyperplaneSeriesFunctional f hf).ker.subtypeL

theorem hyperplaneOperator_injective (f : ∀ n, StrongDual ℝ (A.sourceBlock n))
    (hf : ∀ n, ‖f n‖ ≤ 1) : Function.Injective (A.hyperplaneOperator f hf) :=
  fun _ _ h ↦ Subtype.ext (A.operator_injective h)

/-- The domain presentation of the actual hyperplane's Polish range. -/
noncomputable def hyperplanePolishRange
    (f : ∀ n, StrongDual ℝ (A.sourceBlock n)) (hf : ∀ n, ‖f n‖ ≤ 1) :
    PolishSubgroup (Multiplicative A.Ambient) := by
  let : CompleteSpace (limitHyperplaneSeriesFunctional f hf).ker :=
    (limitHyperplaneSeriesFunctional f hf).isClosed_ker.completeSpace_coe
  exact operatorPolishRange (A.hyperplaneOperator f hf) (A.hyperplaneOperator_injective f hf)

theorem tendsto_operatorInStage_of_smallVectorStagePoint
    (u : ∀ n, A.sourceBlock n) (γ : CountableOrdinal)
    (h : Tendsto (fun n ↦ A.smallVectorStagePoint γ n (u n)) atTop
      (@nhds _ (A.stage γ).topology 1)) :
    letI := operatorStageTopology A.operator A.operator_injective γ
    Tendsto (fun n ↦ operatorInStage A.operator A.operator_injective γ (lp.single 1 n (u n)))
      atTop (𝓝 0) := by
  have hEq : (fun n ↦ operatorInStage A.operator A.operator_injective γ (lp.single 1 n (u n))) =
      (fun n ↦ A.smallVectorStagePoint γ n (u n)) := funext fun n ↦ Subtype.ext rfl
  rw [hEq]
  exact h

/-- The restricted and unrestricted weighted ranges have identical canonical
Solecki stages through the terminal limit. -/
-- @node: lem:lim-lem-towers
lemma lim_lem_towers (hLim : Order.IsSuccLimit limit.val)
    (u : ∀ n, A.sourceBlock n) (hu : ∀ n, ‖u n‖ = 1)
    (hEarly : ∀ γ : CountableOrdinal, γ.val < limit.val →
      Tendsto (fun n ↦ A.smallVectorStagePoint γ n (u n)) atTop
        (@nhds _ (A.stage γ).topology 1))
    (f : ∀ n, StrongDual ℝ (A.sourceBlock n)) (hf : ∀ n, ‖f n‖ ≤ 1)
    (hEval : ∀ n, f n (u n) = 1)
    (γ : CountableOrdinal) (hγ : γ.val ≤ limit.val) :
    soleckiStage (A.hyperplanePolishRange f hf) γ = A.stage γ := by
  let F := limitHyperplaneSeriesFunctional f hf
  let v (n : ℕ) : A.Domain := lp.single 1 n (u n)
  have hvNorm (n : ℕ) : ‖v n‖ ≤ 1 := by
    rw [show ‖v n‖ = ‖u n‖ from lp.norm_single (by norm_num) n (u n), hu n]
  have hvEval (n : ℕ) : F (v n) = 1 :=
    (limitHyperplaneSeriesFunctional_single f hf n (u n)).trans (hEval n)
  exact soleckiStages_eq_of_hyperplaneSmallDirections A.operator A.operator_injective
    A.operator_denseRange limit hLim F (norm_limitHyperplaneSeriesFunctional_le f hf) v hvNorm hvEval
    (fun a ha ↦ A.tendsto_operatorInStage_of_smallVectorStagePoint u a (hEarly a ha)) γ hγ

end Papers.ComplexityPolishSubgroups20261115.LimitDifference.CofinalAssembly
