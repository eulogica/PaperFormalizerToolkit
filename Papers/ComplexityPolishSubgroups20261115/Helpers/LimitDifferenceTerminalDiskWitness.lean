module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.LimitDifferenceTerminalProposition

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.LimitDifference.CofinalAssembly

open Filter Set Topology TopologicalSpace BorelHierarchy
open scoped ENNReal Ordinal Pointwise

attribute [local instance] AdditiveHilbertRangeWitness.instNormedAddCommGroup
  AdditiveHilbertRangeWitness.instNormedSpace AdditiveHilbertRangeWitness.instCompleteSpace
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

variable {limit : CountableOrdinal} (A : CofinalAssembly limit)

local instance : PolishSpace (Multiplicative A.Ambient) :=
  inferInstanceAs (PolishSpace A.Ambient)

/-- At the common terminal predecessor in the weighted example, the two
closed disks are comparable even though the next first-stage carriers differ.
Thus comparison of the actual ambient closed unit-ball images is insufficient. -/
theorem lim_rem_terminal_disk_witness
    (u : ∀ n, A.sourceBlock n) (hu : ∀ n, ‖u n‖ = 1)
    (hLimit : Tendsto (fun n ↦ A.smallVectorStagePoint limit n (u n)) atTop
      (@nhds _ (A.stage limit).topology 1))
    (f : ∀ n, StrongDual ℝ (A.sourceBlock n)) (hf : ∀ n, ‖f n‖ ≤ 1)
    (hEval : ∀ n, f n (u n) = 1) :
    letI := operatorStageUniformity A.operator A.operator_injective limit
    letI := operatorStageTopology A.operator A.operator_injective limit
    letI := (operatorStageFrechet A.operator A.operator_injective limit).toIsUniformAddGroup
    letI := (operatorStageFrechet A.operator A.operator_injective limit).toContinuousSMul
    letI := operatorStagePolish A.operator A.operator_injective limit
    let S := operatorInStage A.operator A.operator_injective limit
    let F := limitHyperplaneSeriesFunctional f hf
    let T := S.comp F.ker.subtypeL
    (operatorGaugeDisk T ⊆ operatorGaugeDisk S ∧
      operatorGaugeDisk S ⊆ (2 : ℝ) • operatorGaugeDisk T) ∧
    linearFirstStage T ≠ linearFirstStage S := by
  let I := operatorStageSpace A.operator A.operator_injective limit
  let : UniformSpace I := operatorStageUniformity A.operator A.operator_injective limit
  let : TopologicalSpace I := operatorStageTopology A.operator A.operator_injective limit
  let hI := operatorStageFrechet A.operator A.operator_injective limit
  let : IsUniformAddGroup I := hI.toIsUniformAddGroup
  let : ContinuousSMul ℝ I := hI.toContinuousSMul
  let : PolishSpace I := operatorStagePolish A.operator A.operator_injective limit
  let : PolishSpace (Multiplicative I) := operatorStagePolish A.operator A.operator_injective limit
  let : IsTopologicalGroup (Multiplicative I) := (A.stage limit).topologicalGroup
  let : PseudoMetricSpace I := pseudoMetrizableSpacePseudoMetric _
  let S := operatorInStage A.operator A.operator_injective limit
  let F := limitHyperplaneSeriesFunctional f hf
  let T := S.comp F.ker.subtypeL
  let v (n : ℕ) : A.Domain := lp.single 1 n (u n)
  have hvNorm (n : ℕ) : ‖v n‖ ≤ 1 := by
    rw [show ‖v n‖ = ‖u n‖ from lp.norm_single (by norm_num) n (u n), hu n]
  have hvEval (n : ℕ) : F (v n) = 1 :=
    (limitHyperplaneSeriesFunctional_single f hf n (u n)).trans (hEval n)
  have hV := A.tendsto_operatorInStage_of_smallVectorStagePoint u limit hLimit
  refine ⟨limitHyperplane_closed_ball_comparison S F
    (norm_limitHyperplaneSeriesFunctional_le f hf) v hvNorm hvEval hV, ?_⟩
  let : CompleteSpace F.ker := F.isClosed_ker.completeSpace_coe
  have hS : Function.Injective S := operatorInStage_injective A.operator A.operator_injective limit
  have hT : Function.Injective T := hS.comp Subtype.val_injective
  let P := operatorPolishRange T hT
  let Q := operatorPolishRange S hS
  have hRange : (P.subgroup : Set (Multiplicative I)) = A.terminalHyperplane f hf := by
    ext y
    change (∃ x : F.ker, T x = y) ↔ (∃ x : F.ker, A.operator x.val = y.val)
    exact ⟨fun ⟨x, h⟩ ↦ ⟨x, congrArg Subtype.val h⟩,
      fun ⟨x, h⟩ ↦ ⟨x, Subtype.ext h⟩⟩
  have hPi : IsPi (Multiplicative I) 3 (P.subgroup : Set _) := by
    rw [hRange]
    exact (A.isDifferencePi_two_terminalHyperplane f hf).to_pi_succ
      (show (0 : Ordinal.{0}) < 2 by norm_num)
  have hFirst := soleckiFirstPolishSubgroup_le_of_isPi_three P P.subgroup le_rfl hPi
  intro hEq
  change linearFirstStage T = linearFirstStage S at hEq
  have hMem : Multiplicative.ofAdd (S (v 0)) ∈ (soleckiFirstPolishSubgroup Q).subgroup :=
    soleckiFirstPolishSubgroup_contains Q (show Multiplicative.ofAdd (S (v 0)) ∈ Q.subgroup from
      ⟨v 0, rfl⟩)
  have hMemP : Multiplicative.ofAdd (S (v 0)) ∈ (soleckiFirstPolishSubgroup P).subgroup := by
    change Multiplicative.ofAdd (S (v 0)) ∈ ((soleckiFirstPolishSubgroup P).subgroup : Set _)
    change Multiplicative.ofAdd (S (v 0)) ∈ ((soleckiFirstPolishSubgroup Q).subgroup : Set _) at hMem
    rw [soleckiFirstPolishSubgroup_carrier, ← linearFirstStage_eq_soleckiFirst T hT, hEq]
    rwa [soleckiFirstPolishSubgroup_carrier, ← linearFirstStage_eq_soleckiFirst S hS] at hMem
  obtain ⟨x, hx⟩ : ∃ x : F.ker, T x = S (v 0) := hFirst hMemP
  have hX : x.val = v 0 := hS hx
  have hZero : F x.val = 0 := x.property
  rw [hX, hvEval] at hZero
  exact one_ne_zero hZero

end Papers.ComplexityPolishSubgroups20261115.LimitDifference.CofinalAssembly
