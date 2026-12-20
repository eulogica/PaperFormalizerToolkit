module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.LimitDifferenceActualTerminal
public import Papers.ComplexityPolishSubgroups20261115.Helpers.LimitDifferenceSuccessorModels
public import Papers.ComplexityPolishSubgroups20261115.Helpers.LimitHyperplaneCorrection

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.LimitDifference.CofinalAssembly

open Filter Set Topology BorelHierarchy
open scoped ENNReal

attribute [local instance] AdditiveHilbertRangeWitness.instNormedAddCommGroup
  AdditiveHilbertRangeWitness.instNormedSpace AdditiveHilbertRangeWitness.instCompleteSpace
local instance terminalStrictTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

variable {limit : CountableOrdinal} (A : CofinalAssembly limit)

local instance terminalStrictAmbientPolish : PolishSpace (Multiplicative A.Ambient) :=
  inferInstanceAs (PolishSpace A.Ambient)

/-- If the constructed unit directions vanish in the terminal topology, the
literal hyperplane image has the required strict pointclass in that topology. -/
theorem terminalHyperplane_strict
    (f : ∀ n, StrongDual ℝ (A.sourceBlock n)) (hf : ∀ n, ‖f n‖ ≤ 1)
    (v : ℕ → A.Domain) (hvNorm : ∀ n, ‖v n‖ ≤ 1)
    (hvEval : ∀ n, limitHyperplaneSeriesFunctional f hf (v n) = 1)
    (hv : letI := operatorStageTopology A.operator A.operator_injective limit
      Tendsto (fun n ↦ operatorInStage A.operator A.operator_injective limit (v n))
        atTop (𝓝 0)) :
    @IsDifferencePi (A.stage limit).subgroup (A.stage limit).topology 2
        (A.terminalHyperplane f hf) ∧
      ¬ @IsSigma (A.stage limit).subgroup (A.stage limit).topology 2
        (A.terminalHyperplane f hf) := by
  refine ⟨A.isDifferencePi_two_terminalHyperplane f hf, ?_⟩
  let S := operatorStageSpace A.operator A.operator_injective limit
  letI : UniformSpace S := operatorStageUniformity A.operator A.operator_injective limit
  letI : TopologicalSpace S := operatorStageTopology A.operator A.operator_injective limit
  let hS := operatorStageFrechet A.operator A.operator_injective limit
  letI : IsUniformAddGroup S := hS.toIsUniformAddGroup
  letI : ContinuousSMul ℝ S := hS.toContinuousSMul
  let R := operatorInStage A.operator A.operator_injective limit
  let F := limitHyperplaneSeriesFunctional f hf
  have hRange : A.terminalHyperplane f hf = range (R.comp F.ker.subtypeL) := by
    ext y
    change (∃ x : F.ker, A.operator x.val = Multiplicative.toAdd y.val) ↔
      ∃ x : F.ker, R x.val = y
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩,
      fun ⟨x, hx⟩ ↦ ⟨x, congrArg Subtype.val hx⟩⟩
  change ¬ IsSigma S 2 (A.terminalHyperplane f hf)
  rw [hRange]
  exact not_isSigma_two_limitHyperplane_range R
    (operatorInStage_injective A.operator A.operator_injective limit) F
    (norm_limitHyperplaneSeriesFunctional_le f hf) v hvNorm hvEval hv

end Papers.ComplexityPolishSubgroups20261115.LimitDifference.CofinalAssembly
