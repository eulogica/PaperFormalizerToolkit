module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.LimitDifferenceSmallVectorStageModels
public import Papers.ComplexityPolishSubgroups20261115.Helpers.LimitDifferenceSuccessorModels

/-! # Supported small vectors in the cofinal weighted assembly -/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.LimitDifference.CofinalAssembly

open Filter Topology
open scoped ENNReal Ordinal

noncomputable section

local instance smallVectorsOneLeTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

attribute [local instance] AdditiveHilbertRangeWitness.instNormedAddCommGroup
  AdditiveHilbertRangeWitness.instNormedSpace AdditiveHilbertRangeWitness.instCompleteSpace

variable {limit : CountableOrdinal} (A : CofinalAssembly limit)

local instance smallVectorsAmbientPolish : PolishSpace (Multiplicative A.Ambient) :=
  inferInstanceAs (PolishSpace A.Ambient)

local instance smallVectorsTargetPolish (n : ℕ) : PolishSpace (Multiplicative (A.targetBlock n)) :=
  inferInstanceAs (PolishSpace (A.targetBlock n))

local instance smallVectorsGlobalTopology (γ : CountableOrdinal) :
    TopologicalSpace (A.stage γ).subgroup := (A.stage γ).topology

local instance smallVectorsBlockTopology (n : ℕ) (γ : CountableOrdinal) :
    TopologicalSpace (A.blockStage n γ).subgroup := (A.blockStage n γ).topology

/-- The actual weighted images of unit single-coordinate directions converge to the
identity in all earlier intrinsic stages and in the intrinsic limit stage. The unit
norm is measured in the domain, which defines the transported Banach range norm. -/
-- @node: lem:lim-lem-small
lemma lim_lem_small (hLim : Order.IsSuccLimit limit.val) :
    ∃ u : ∀ n, A.sourceBlock n,
      (∀ n, ‖u n‖ = 1) ∧ (∀ n, ‖lp.single 1 n (u n)‖ = 1) ∧
      (∀ n m : ℕ, m ≠ n → (A.operator (lp.single 1 n (u n))) m = 0) ∧
      (∀ γ : CountableOrdinal, γ.val < limit.val →
        Tendsto (fun n ↦ A.smallVectorStagePoint γ n (u n)) atTop
          (@nhds _ (A.stage γ).topology 1)) ∧
      Tendsto (fun n ↦ A.smallVectorStagePoint limit n (u n)) atTop
        (@nhds _ (A.stage limit).topology 1) := by
  let hI (n : ℕ) : Function.Injective (A.blockOperator n) := (A.block n).denseOperator_injective
  let S n := operatorSuccessorModel (A.blockOperator n) (hI n) (A.predecessor n)
  let V j := operatorSuccessorModel A.operator A.operator_injective (A.predecessor j)
  let (n : ℕ) : NormedAddCommGroup (S n) :=
    operatorSuccessorModelNormedGroup (A.blockOperator n) (hI n) (A.predecessor n)
  let (n : ℕ) : NormedSpace ℝ (S n) :=
    operatorSuccessorModelNormedSpace (A.blockOperator n) (hI n) (A.predecessor n)
  let (j : ℕ) : NormedAddCommGroup (V j) :=
    operatorSuccessorModelNormedGroup A.operator A.operator_injective (A.predecessor j)
  let (j : ℕ) : NormedSpace ℝ (V j) :=
    operatorSuccessorModelNormedSpace A.operator A.operator_injective (A.predecessor j)
  let eS (n : ℕ) : S n ≃ₜ (A.blockStage n (A.predecessor n).succ).subgroup :=
    operatorSuccessorModelHomeomorph (A.blockOperator n) (hI n) (A.predecessor n)
  let eV (j : ℕ) : V j ≃ₜ (A.stage (A.predecessor j).succ).subgroup :=
    operatorSuccessorModelHomeomorph A.operator A.operator_injective (A.predecessor j)
  let iS (n : ℕ) : S n →ₗ[ℝ] A.targetBlock n :=
    (operatorSuccessorModelInclusion (A.blockOperator n) (hI n) (A.predecessor n)).toLinearMap
  let iV (j : ℕ) : V j →ₗ[ℝ] A.Ambient :=
    (operatorSuccessorModelInclusion A.operator A.operator_injective (A.predecessor j)).toLinearMap
  have hS (n : ℕ) (x : S n) : iS n x = Multiplicative.toAdd (eS n x).val :=
    (congrArg Multiplicative.toAdd (coe_operatorSuccessorModelHomeomorph
      (A.blockOperator n) (hI n) (A.predecessor n) x)).symm
  have hV (j : ℕ) (y : V j) : iV j y = Multiplicative.toAdd (eV j y).val :=
    (congrArg Multiplicative.toAdd (coe_operatorSuccessorModelHomeomorph
      A.operator A.operator_injective (A.predecessor j) y)).symm
  obtain ⟨u, hu, hUnit, _, hEarly, hLimit⟩ :=
    A.exists_smallVectorDiagonal_of_stageModels hLim eS eV iS iV hS hV
  refine ⟨u, hu, hUnit, ?_, hEarly, hLimit⟩
  intro n m hm
  rw [A.operator_apply, lp.single_apply_ne _ _ _ hm, map_zero, smul_zero]

end

end Papers.ComplexityPolishSubgroups20261115.LimitDifference.CofinalAssembly
