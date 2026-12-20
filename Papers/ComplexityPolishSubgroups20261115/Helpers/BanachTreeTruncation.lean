module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.TreeFiniteForest
public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachTreeLemmas

/-!
# Exact weighted node values after finite-subtree truncation

These identities concern the literal leaf mask. They are proved on every leaf
assignment by rank recursion, without assuming a desired stage-membership or
norm conclusion. The outside-forest branch uses the proved finite boundary.
-/

@[expose] public section

set_option autoImplicit false

namespace Papers.ComplexityPolishSubgroups20261115.BanachTree

open Set Filter Topology
open scoped OnePoint
open SequenceGroups

variable (s : CofinalSystem) {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {α : CountableOrdinal}

/-- Exact source node-mask formula, before any Banach-space membership conclusion. -/
theorem nodeValue_truncateLeaves (F : Finset (s.Node α)) (x : s.Ambient α Z)
    (u : s.Node α) :
    nodeValue s (s.truncateLeaves F x) u =
      @ite Z (u ∈ s.finiteForest F) (Classical.propDecidable _) (nodeValue s x u) 0 := by
  classical
  refine (s.node_wellFounded α).induction
    (C := fun v ↦ nodeValue s (s.truncateLeaves F x) v =
      if v ∈ s.finiteForest F then nodeValue s x v else 0) u ?_
  intro u ih
  by_cases hz : (s.level u).val = 0
  · rw [nodeValue_leaf s (s.truncateLeaves F x) ⟨u, hz⟩,
      nodeValue_leaf s x ⟨u, hz⟩, s.truncateLeaves_apply]
  · rw [nodeValue_positive s _ u hz]
    by_cases hu : u ∈ s.finiteForest F
    · rw [if_pos hu, nodeValue_positive s x u hz]
      congr 1
      funext n
      rw [row_positive s _ u hz n, row_positive s x u hz n,
        ih (s.child u hz n) (s.child_lt u hz n),
        if_pos (s.child_mem_finiteForest hu hz n)]
    · rw [if_neg hu]
      have he : ∀ᶠ n in atTop, s.child u hz n ∉ s.finiteForest F :=
        (s.finite_boundary_child_indices F u hu hz).eventually_cofinite_notMem.filter_mono
          Filter.atTop_le_cofinite
      have hr : row s (s.truncateLeaves F x) u =ᶠ[atTop] fun _ ↦ (0 : Z) := by
        filter_upwards [he] with n hn
        rw [row_positive s _ u hz n, ih (s.child u hz n) (s.child_lt u hz n),
          if_neg hn, smul_zero]
      exact (show Tendsto (row s (s.truncateLeaves F x) u) atTop (𝓝 (0 : Z)) from
        tendsto_const_nhds.congr' hr.symm).limUnder_eq

/-- Positive rows are the corresponding childwise masks of the original weighted row. -/
theorem row_truncateLeaves (F : Finset (s.Node α)) (x : s.Ambient α Z)
    (u : s.Node α) (hu : (s.level u).val ≠ 0) (n : ℕ) :
    row s (s.truncateLeaves F x) u n =
      @ite Z (s.child u hu n ∈ s.finiteForest F) (Classical.propDecidable _)
        (row s x u n) 0 := by
  classical
  rw [row_positive s _ u hu n, nodeValue_truncateLeaves]
  split_ifs with h
  · rw [row_positive s x u hu n]
  · exact smul_zero _

/-- Every retained node keeps its entire continuous-row function, including its limit. -/
theorem rowFunction_truncateLeaves_of_mem (F : Finset (s.Node α))
    (x : s.Ambient α Z) (u : s.Node α) (hu : u ∈ s.finiteForest F) :
    rowFunction s (s.truncateLeaves F x) u = rowFunction s x u := by
  classical
  funext t
  refine OnePoint.rec ?_ (fun n ↦ ?_) t
  · simp only [rowFunction_infty, nodeValue_truncateLeaves, if_pos hu]
  · rw [rowFunction_nat, rowFunction_nat]
    by_cases hz : (s.level u).val = 0
    · rw [row_leaf s _ ⟨u, hz⟩ n, row_leaf s x ⟨u, hz⟩ n,
        s.truncateLeaves_apply, if_pos hu]
    · rw [row_truncateLeaves s F x u hz n,
        if_pos (s.child_mem_finiteForest hu hz n)]

/-- An outside node has an eventually zero weighted row. -/
theorem row_truncateLeaves_eventually_zero (F : Finset (s.Node α))
    (x : s.Ambient α Z) (u : s.Node α) (hu : u ∉ s.finiteForest F) :
    row s (s.truncateLeaves F x) u =ᶠ[atTop] fun _ ↦ (0 : Z) := by
  classical
  by_cases hz : (s.level u).val = 0
  · filter_upwards [] with n
    rw [row_leaf s _ ⟨u, hz⟩ n, s.truncateLeaves_apply, if_neg hu]
  · have he : ∀ᶠ n in atTop, s.child u hz n ∉ s.finiteForest F :=
      (s.finite_boundary_child_indices F u hu hz).eventually_cofinite_notMem.filter_mono
        Filter.atTop_le_cofinite
    filter_upwards [he] with n hn
    rw [row_truncateLeaves s F x u hz n, if_neg hn]

/-- Every outside row is genuinely continuous at infinity, with limit zero. -/
theorem continuous_rowFunction_truncateLeaves_of_not_mem (F : Finset (s.Node α))
    (x : s.Ambient α Z) (u : s.Node α) (hu : u ∉ s.finiteForest F) :
    Continuous (rowFunction s (s.truncateLeaves F x) u) := by
  classical
  apply (OnePoint.continuous_iff_from_nat _).2
  change Tendsto (row s (s.truncateLeaves F x) u) atTop
    (𝓝 (nodeValue s (s.truncateLeaves F x) u))
  rw [nodeValue_truncateLeaves, if_neg hu]
  exact tendsto_const_nhds.congr' (row_truncateLeaves_eventually_zero s F x u hu).symm

end Papers.ComplexityPolishSubgroups20261115.BanachTree
