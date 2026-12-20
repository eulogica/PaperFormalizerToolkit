module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachTreePrintedTower
public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachTreePrintedRelativePiThree

@[expose] public section

set_option autoImplicit false

namespace Papers.ComplexityPolishSubgroups20261115

open BanachTree SequenceGroups TopologicalSpace
open scoped Ordinal

/-- The two literal weighted-tree towers in the zero stage, with their
intrinsic topologies and the exact terminal ranks. -/
-- @node: thm:thm-printed-solecki-stages
theorem thm_printed_solecki_stages (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Z] [SeparableSpace Z] [Nontrivial Z] (α : CountableOrdinal) (hα : 0 < α.val) :
    let T := treePolishStage chosenCofinalSystem (Z := Z) (α := α) α.val
    let B := treePolishBefore chosenCofinalSystem (Z := Z) (α := α) hα.ne'
    (∀ (β : CountableOrdinal) (hβα : 1 + β.val ≤ α.val),
      let Q := treePolishBefore chosenCofinalSystem (Z := Z) (α := α)
        (treePrintedIndex_pos β hβα).ne'
      soleckiStage T β = Q ∧ soleckiStage B β = Q) ∧
    ∀ ρ : CountableOrdinal, α.val = 1 + ρ.val →
      soleckiRank T = ρ.val + 1 ∧ soleckiRank B = ρ.val := by
  let s := chosenCofinalSystem
  let T := treePolishStage s (Z := Z) (α := α) α.val
  let B := treePolishBefore s (Z := Z) (α := α) hα.ne'
  have hTB : T.subgroup ≤ B.subgroup := treePolishStage_le_before s hα.ne' le_rfl
  refine ⟨fun β hβα ↦ ⟨?_, ?_⟩, fun ρ hαρ ↦ ?_⟩
  · exact treeSoleckiStage_eq_before s hα T le_rfl hTB β hβα
  · exact treeSoleckiStage_eq_before s hα B hTB le_rfl β hβα
  · apply treePrintedTerminalRanks s hα ρ hαρ
    intro γ hγ hγα
    exact treePolishStage_ne_before s γ hγ (printedRelativeStage_not_isSigma_three s hγ hγα)

end Papers.ComplexityPolishSubgroups20261115
