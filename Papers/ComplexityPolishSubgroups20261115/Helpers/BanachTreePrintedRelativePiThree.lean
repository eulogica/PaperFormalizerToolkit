module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachTreePrintedInsertionContinuity
public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachTreePrintedCubeInsertion

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.BanachTree

open Set Filter Topology TopologicalSpace SequenceGroups BorelHierarchy
open scoped ZeroAtInfty

noncomputable section

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The finite path-weight assertion in its suffix-product form, as in the manuscript. -/
theorem finite_printedSuffixScale_descendants (s : CofinalSystem) {α : CountableOrdinal}
    (w : s.Node α) (R : ℝ) :
    {u : s.Node α | ∃ q, w.val ++ q = u.val ∧ printedPathScale q ≤ R}.Finite := by
  apply (finite_printedPathScale_descendants s w (printedPathScale w.val * R)).subset
  rintro u ⟨q, hq, hR⟩
  refine ⟨⟨q, hq⟩, ?_⟩
  rw [← hq, printedPathScale_append]
  exact mul_le_mul_of_nonneg_left hR (printedPathScale_pos w.val).le

/-- The inserted leaf and node values divide by the product on the path from the
branch root, written here as the literal suffix product. -/
theorem printedInsertionValue_of_branch_suffix (s : CofinalSystem) {α γ : CountableOrdinal}
    (hγ : 0 < γ.val) (v : s.Node α) (hv : (s.level v).val = γ.val) (t : ℕ → Z)
    {u : s.Node α} {j : ℕ} {q : List ℕ}
    (hq : (printedInsertionChild s hγ v hv j).val ++ q = u.val) :
    printedInsertionValue s hγ v hv t u = (printedPathScale q)⁻¹ • t j := by
  rw [printedInsertionValue_of_branch s hγ v hv t (show PrintedBranch s hγ v hv u j from ⟨q, hq⟩),
    ← hq, printedPathScale_append]
  congr 1
  field_simp [(printedPathScale_pos _).ne', (printedPathScale_pos q).ne']

/-- Inserting one scaled cube row into the actual projective predecessor reduces the
zero-limit trace to membership in the stage of the selected positive rank. -/
theorem printedRelativeStage_not_isSigma_three [Nontrivial Z] (s : CofinalSystem)
    {α γ : CountableOrdinal} (hγ : 0 < γ.val) (hγα : γ.val ≤ α.val) :
    ¬ @IsSigma (beforeSpace s (Z := Z) (α := α) γ.val) (beforeTopology s γ.val) 3
      (printedRelativeStage (Z := Z) (α := α) s γ) := by
  let : TopologicalSpace (beforeSpace s (Z := Z) (α := α) γ.val) := beforeTopology s γ.val
  obtain ⟨v, hv⟩ := s.exists_node_level hγα
  obtain ⟨z, hz⟩ := exists_norm_eq Z (zero_le_one : (0 : ℝ) ≤ 1)
  let T := printedCubeToC0 z hz
  let f (a : RealSequenceCube) : beforeSpace s (Z := Z) (α := α) γ.val :=
    printedInsertionBefore s hγ v hv (T a) (printedC0Tendsto (T a))
  have hCont : Continuous f :=
    (continuous_printedInsertionBefore s hγ v hv).comp (continuous_printedCubeToC0 z hz)
  have hTrace : f ⁻¹' printedRelativeStage (Z := Z) (α := α) s γ = c0CubeTrace := by
    ext a
    change printedInsertionLeaves s hγ v hv (T a) ∈ treeCarrier s γ.val ↔ a ∈ c0CubeTrace
    exact (printedInsertion_mem_treeCarrier_iff s hγ v hv (T a) (printedC0Tendsto (T a))).trans
      (printedCube_weighted_row_converges_iff z hz a)
  intro hSigma
  exact lem_c0_cube_trace (hTrace ▸ hSigma.preimage hCont)

/-- The exact relative class of the weighted Banach stage `X_γ` in `X_{<γ}`,
with the actual projective topology and the fixed cofinal tree of the manuscript. -/
-- @node: lem:lem-printed-relative-pi3
lemma printed_relative_pi3 [CompleteSpace Z] [SeparableSpace Z] [Nontrivial Z]
    (α γ : CountableOrdinal) (hγ : 0 < γ.val) (hγα : γ.val ≤ α.val) :
    let X := weightedBeforeSpace (Z := Z) α γ.val
    let t := beforeTopology chosenCofinalSystem (Z := Z) (α := α) γ.val
    let S := printedRelativeStage (Z := Z) (α := α) chosenCofinalSystem γ
    @IsPi X t 3 S ∧ ¬ @IsSigma X t 3 S := by
  exact ⟨printedRelativeStage_isPi_three chosenCofinalSystem hγ,
    printedRelativeStage_not_isSigma_three chosenCofinalSystem hγ hγα⟩

end

end Papers.ComplexityPolishSubgroups20261115.BanachTree
