module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.LimitDifferenceCofinalHyperplane
public import Papers.ComplexityPolishSubgroups20261115.Helpers.LimitDifferenceActualTerminalStrict

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.LimitDifference.CofinalAssembly

open Filter Topology Set BorelHierarchy
open scoped ENNReal

attribute [local instance] AdditiveHilbertRangeWitness.instNormedAddCommGroup
  AdditiveHilbertRangeWitness.instNormedSpace AdditiveHilbertRangeWitness.instCompleteSpace
local instance terminalPropositionTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

variable {limit : CountableOrdinal} (A : CofinalAssembly limit)

local instance terminalPropositionAmbientPolish : PolishSpace (Multiplicative A.Ambient) :=
  inferInstanceAs (PolishSpace A.Ambient)

theorem hyperplaneOperator_compact (f : ∀ n, StrongDual ℝ (A.sourceBlock n))
    (hf : ∀ n, ‖f n‖ ≤ 1) : IsCompactOperator (A.hyperplaneOperator f hf) :=
  A.operator_compact.comp_clm (limitHyperplaneSeriesFunctional f hf).ker.subtypeL

theorem mem_terminalHyperplane_iff_mem_hyperplanePolishRange
    (f : ∀ n, StrongDual ℝ (A.sourceBlock n)) (hf : ∀ n, ‖f n‖ ≤ 1)
    (y : (A.stage limit).subgroup) :
    y ∈ A.terminalHyperplane f hf ↔ y.val ∈ (A.hyperplanePolishRange f hf).subgroup :=
  Iff.rfl

/-- The actual hyperplane constructed from the norming coordinate functionals
is a second multiplicative difference set and fails the second additive
bound in the original terminal topology. -/
-- @node: prop:lim-prop-terminal
lemma lim_prop_terminal
    (u : ∀ n, A.sourceBlock n) (hu : ∀ n, ‖u n‖ = 1)
    (hLimit : Tendsto (fun n ↦ A.smallVectorStagePoint limit n (u n)) atTop
      (@nhds _ (A.stage limit).topology 1))
    (f : ∀ n, StrongDual ℝ (A.sourceBlock n)) (hf : ∀ n, ‖f n‖ ≤ 1)
    (hEval : ∀ n, f n (u n) = 1) :
    @IsDifferencePi (A.stage limit).subgroup (A.stage limit).topology 2
        (A.terminalHyperplane f hf) ∧
      ¬ @IsSigma (A.stage limit).subgroup (A.stage limit).topology 2
        (A.terminalHyperplane f hf) := by
  let v (n : ℕ) : A.Domain := lp.single 1 n (u n)
  have hvNorm (n : ℕ) : ‖v n‖ ≤ 1 := by
    rw [show ‖v n‖ = ‖u n‖ from lp.norm_single (by norm_num) n (u n), hu n]
  have hvEval (n : ℕ) : limitHyperplaneSeriesFunctional f hf (v n) = 1 :=
    (limitHyperplaneSeriesFunctional_single f hf n (u n)).trans (hEval n)
  exact A.terminalHyperplane_strict f hf v hvNorm hvEval
    (A.tendsto_operatorInStage_of_smallVectorStagePoint u limit hLimit)

end Papers.ComplexityPolishSubgroups20261115.LimitDifference.CofinalAssembly
