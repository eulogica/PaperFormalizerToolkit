module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachTreeTruncationNorm

/-!
# The exact printed finite-subtree truncation lemma

The named source theorem specializes to the actual chosen ordinal cofinal system.
Every norm below is the prescribed norm identified with the constructed Banach
norm in printed_banach. The strict-level top bound is an implication, so gamma=0
and finite sets containing gamma-level nodes remain in the primary conclusion.
-/

@[expose] public section

set_option autoImplicit false

namespace Papers.ComplexityPolishSubgroups20261115.BanachTree

open SequenceGroups
open TopologicalSpace

/-- The manuscript's leaf-coordinate P_F map, with the literal finite-forest support. -/
noncomputable def treeTruncation (s : CofinalSystem) {Z : Type*} [Zero Z]
    {α : CountableOrdinal} (F : Finset (s.Node α)) (x : s.Ambient α Z) : s.Ambient α Z :=
  s.truncateLeaves F x

-- @node: lem:lem-printed-truncation
/-- Lemma printed-truncation, retaining membership, exact values and both norm assertions. -/
theorem printed_truncation {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Z] [SeparableSpace Z] [Nontrivial Z]
    (α : CountableOrdinal) (_hα : 0 < α.val) {γ : Ordinal} (hγα : γ ≤ α.val)
    (x : treeSpace chosenCofinalSystem (Z := Z) (α := α) γ)
    (F : Finset (chosenCofinalSystem.Node α))
    (hF : ∀ v ∈ F, (chosenCofinalSystem.level v).val ≤ γ) :
    let y := treeTruncation chosenCofinalSystem F x.val
    y ∈ treeCarrier chosenCofinalSystem α.val ∧
    (∀ u : chosenCofinalSystem.Node α,
      nodeValue chosenCofinalSystem y u =
        @ite Z (u ∈ chosenCofinalSystem.finiteForest F) (Classical.propDecidable _)
          (nodeValue chosenCofinalSystem x.val u) 0) ∧
    (∀ (ξ : Ordinal) (hξγ : ξ ≤ γ),
      prescribedNorm chosenCofinalSystem (truncatedTree chosenCofinalSystem F x hF ξ) ≤
        prescribedNorm chosenCofinalSystem (treeInclusion chosenCofinalSystem hξγ x)) ∧
    (0 < γ → (∀ v ∈ F, (chosenCofinalSystem.level v).val < γ) →
      prescribedNorm chosenCofinalSystem
        (truncatedTree chosenCofinalSystem F x hF α.val) ≤
          prescribedNorm chosenCofinalSystem x) := by
  dsimp only
  refine ⟨truncateLeaves_mem_treeCarrier chosenCofinalSystem F x hF α.val,
    nodeValue_truncateLeaves chosenCofinalSystem F x.val, ?_, ?_⟩
  · intro ξ hξγ
    exact prescribedNorm_truncated_le chosenCofinalSystem hξγ F x hF
  · intro hγ hFstrict
    exact prescribedNorm_truncated_top_le chosenCofinalSystem hγ hγα F x hFstrict

end Papers.ComplexityPolishSubgroups20261115.BanachTree
