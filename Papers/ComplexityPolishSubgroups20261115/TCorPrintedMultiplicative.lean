module

public import Papers.ComplexityPolishSubgroups20261115.TThmPrintedSoleckiStages
public import Papers.ComplexityPolishSubgroups20261115.TTheoremComplexity

@[expose] public section

set_option autoImplicit false

namespace Papers.ComplexityPolishSubgroups20261115

open BanachTree BorelHierarchy Order SequenceGroups Set TopologicalSpace
open scoped Ordinal

noncomputable section

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [CompleteSpace Z] [SeparableSpace Z] [Nontrivial Z]

/-- The lower bound for the literal leaf carrier transports to the intrinsic topology
of the same strict-before subgroup. -/
theorem treePolishStage_in_before_not_isSigma_three (s : CofinalSystem)
    {α γ : CountableOrdinal} (hγ : 0 < γ.val) (hγα : γ.val ≤ α.val) :
    let T := treePolishStage s (Z := Z) (α := α) γ.val
    let B := treePolishBefore s (Z := Z) (α := α) hγ.ne'
    ¬ @IsSigma B.subgroup B.topology 3 {x | (x : TreeAmbient s (Z := Z) (α := α)) ∈ T.subgroup} := by
  let T := treePolishStage s (Z := Z) (α := α) γ.val
  let B := treePolishBefore s (Z := Z) (α := α) hγ.ne'
  let : TopologicalSpace B.subgroup := B.topology
  let : TopologicalSpace (beforeSpace s (Z := Z) (α := α) γ.val) := beforeTopology s γ.val
  let e := treePolishBeforeHomeomorph s (Z := Z) (α := α) hγ.ne'
  have hPreimage :
      e ⁻¹' {x : B.subgroup | (x : TreeAmbient s (Z := Z) (α := α)) ∈ T.subgroup} =
        printedRelativeStage (Z := Z) (α := α) s γ := by
    ext x
    change (e x : TreeAmbient s (Z := Z) (α := α)) ∈ T.subgroup ↔ x.val ∈ treeCarrier s γ.val
    rw [mem_treePolishStage, treePolishBeforeHomeomorph_val]
  change ¬ @IsSigma B.subgroup B.topology 3
    {x | (x : TreeAmbient s (Z := Z) (α := α)) ∈ T.subgroup}
  intro h
  exact printedRelativeStage_not_isSigma_three s hγ hγα (hPreimage ▸ h.preimage e.continuous)

/-- The exact multiplicative class of the top stage over its original zero stage. -/
theorem printedTerminal_exact_pi (α ρ : CountableOrdinal) (hα : 0 < α.val)
    (hαρ : α.val = 1 + ρ.val) :
    let A := TreeAmbient chosenCofinalSystem (Z := Z) (α := α)
    let T := treePolishStage chosenCofinalSystem (Z := Z) (α := α) α.val
    soleckiRank T = ρ.val + 1 ∧ IsPi A (1 + ρ.val + 2) (T.subgroup : Set A) ∧
      ¬ IsSigma A (1 + ρ.val + 2) (T.subgroup : Set A) := by
  let s := chosenCofinalSystem
  let A := TreeAmbient s (Z := Z) (α := α)
  let T := treePolishStage s (Z := Z) (α := α) α.val
  let B := treePolishBefore s (Z := Z) (α := α) hα.ne'
  obtain ⟨hTower, hRanks⟩ := thm_printed_solecki_stages Z α hα
  have hRank : soleckiRank T = ρ.val + 1 := (hRanks ρ hαρ).1
  have hStage : soleckiStage T ρ = B := (hTower ρ hαρ.ge).1.trans
    (treePolishBefore_congr s hαρ.symm (treePrintedIndex_pos ρ hαρ.ge).ne' hα.ne')
  have hNotDifference : ¬ sourceInStageDifferencePi T ρ 2 := by
    change ¬ @IsDifferencePi (soleckiStage T ρ).subgroup (soleckiStage T ρ).topology 2
      {x | (x : A) ∈ T.subgroup}
    rw [hStage]
    intro hD
    let : TopologicalSpace B.subgroup := B.topology
    let : PolishSpace B.subgroup := B.polish
    let : PseudoMetricSpace B.subgroup := pseudoMetrizableSpacePseudoMetric B.subgroup
    have hS := hD.to_sigma_succ (by norm_num : (0 : Ordinal.{0}) < 2)
    exact treePolishStage_in_before_not_isSigma_three s hα le_rfl
      (by simpa only [show (2 : Ordinal.{0}) + 1 = 3 by norm_num] using hS)
  exact ⟨hRank, (soleckiSuccessor_exact_pi_of_not_relative_difference T ρ hRank hNotDifference).2⟩

/-- The exact multiplicative class of the strict-before stage at a positive limit. -/
theorem printedLimitBefore_exact_pi (l : CountableOrdinal) (hl : IsSuccLimit l.val) :
    let A := TreeAmbient chosenCofinalSystem (Z := Z) (α := l)
    let B := treePolishBefore chosenCofinalSystem (Z := Z) (α := l) hl.ne_bot
    soleckiRank B = l.val ∧ IsPi A l.val (B.subgroup : Set A) ∧
      ¬ IsSigma A l.val (B.subgroup : Set A) := by
  let s := chosenCofinalSystem
  let A := TreeAmbient s (Z := Z) (α := l)
  let B := treePolishBefore s (Z := Z) (α := l) hl.ne_bot
  have hα : 0 < l.val := bot_lt_iff_ne_bot.mpr hl.ne_bot
  have hOne : (1 : Ordinal.{0}) + l.val = l.val :=
    Ordinal.one_add_of_omega0_le (Ordinal.omega0_le_of_isSuccLimit hl)
  have hRank : soleckiRank B = l.val := ((thm_printed_solecki_stages Z l hα).2 l hOne.symm).2
  have hNonopen : ¬ IsOpen (B.subgroup : Set A) := by
    intro hOpen
    let z : CountableOrdinal := ⟨0, Ordinal.omega0_pos.trans Ordinal.omega0_lt_omega_one⟩
    have hClosed := B.subgroup.isClosed_of_isOpen hOpen
    have hZero : soleckiStage B z = B := PolishSubgroup.eq_of_subgroup_eq _ _ (by
      rw [soleckiStage_zero_subgroup]
      apply SetLike.coe_injective
      rw [Subgroup.topologicalClosure_coe, hClosed.closure_eq])
    have hLe := soleckiRank_le_of_stage_eq B z hZero
    rw [hRank] at hLe
    exact (not_le_of_gt hα) hLe
  have hClass := (soleckiLimit_exact_ambient_pi B hNonopen l (Or.inr hl) hRank).2
  rw [hOne] at hClass
  exact ⟨hRank, hClass⟩

/-- The original weighted spaces realize the stated nonselfdual multiplicative
classes and exact Solecki ranks at finite tails and positive countable limits. -/
-- @node: thm:cor-printed-multiplicative
theorem cor_printed_multiplicative (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Z] [SeparableSpace Z] [Nontrivial Z] :
    (∀ (l : CountableOrdinal), l.val = 0 ∨ IsSuccLimit l.val → ∀ n : ℕ,
      let α := CountableOrdinal.one.add (finiteStageIndex l n)
      let A := TreeAmbient chosenCofinalSystem (Z := Z) (α := α)
      let T := treePolishStage chosenCofinalSystem (Z := Z) (α := α) α.val
      soleckiRank T = l.val + n + 1 ∧ IsPi A (1 + l.val + n + 2) (T.subgroup : Set A) ∧
        ¬ IsSigma A (1 + l.val + n + 2) (T.subgroup : Set A)) ∧
    (∀ (l : CountableOrdinal) (hl : IsSuccLimit l.val),
      let A := TreeAmbient chosenCofinalSystem (Z := Z) (α := l)
      let B := treePolishBefore chosenCofinalSystem (Z := Z) (α := l) hl.ne_bot
      soleckiRank B = l.val ∧ IsPi A l.val (B.subgroup : Set A) ∧
        ¬ IsSigma A l.val (B.subgroup : Set A)) := by
  refine ⟨?_, fun l hl ↦ printedLimitBefore_exact_pi (Z := Z) l hl⟩
  intro l _ n
  let ρ := finiteStageIndex l n
  let α := CountableOrdinal.one.add ρ
  have hPos : 0 < α.val := zero_lt_one.trans_le le_self_add
  simpa only [α, ρ, finiteStageIndex_val, add_assoc] using
    (printedTerminal_exact_pi (Z := Z) α ρ hPos rfl)

end

end Papers.ComplexityPolishSubgroups20261115
