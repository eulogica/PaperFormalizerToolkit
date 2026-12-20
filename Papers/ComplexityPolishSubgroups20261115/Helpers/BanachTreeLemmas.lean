module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachTreeArchitecture

/-!
# The manuscript's Banach-tree lemma

The actual weighted stage norms and pointwise real structures are selected below.
The projective clause uses precisely the infimum of all earlier norm topologies,
and is restricted to positive height by the accepted bookkeeping convention.
The proof reuses the audited closed two-c0 and closed projective-product models.
-/

@[expose] public section

set_option autoImplicit false

namespace Papers.ComplexityPolishSubgroups20261115.BanachTree

open TopologicalSpace SequenceGroups

/-- The projective uniformity induces exactly the earlier prescribed norm topologies. -/
theorem printed_banach_projective_topology {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] (α γ : CountableOrdinal) (hγ : γ.val ≠ 0) :
    (beforeProjectiveUniformity chosenCofinalSystem (Z := Z) (α := α) hγ).toTopologicalSpace =
      ⨅ δ : {δ : Ordinal // δ < γ.val},
        induced (beforeInclusion chosenCofinalSystem δ)
          (weightedTreeNormedAddCommGroup (Z := Z)
            α δ.val).toMetricSpace.toUniformSpace.toTopologicalSpace := by
  rw [weightedBefore_topology]
  unfold beforeTopology
  apply iInf_congr
  intro δ
  rw [weightedTree_topology]

/-- Lemma `printed-banach`: separable real Banach stages, norm domination, node continuity,
and the exact positive-height projective Frechet topology. All structures are constructed. -/
-- @node: lem:lem-printed-banach
theorem printed_banach {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Z] [SeparableSpace Z] [Nontrivial Z]
    (α : CountableOrdinal) (_hα : 0 < α.val) :
    (∀ γ : Ordinal, γ ≤ α.val →
      let n := weightedTreeNormedAddCommGroup (Z := Z) α γ
      letI := n
      letI := weightedTreeNormedSpace (Z := Z) α γ
      @CompleteSpace (weightedTreeSpace (Z := Z) α γ) n.toMetricSpace.toUniformSpace ∧
        @SeparableSpace (weightedTreeSpace (Z := Z) α γ)
          n.toMetricSpace.toUniformSpace.toTopologicalSpace ∧
        (∀ x : weightedTreeSpace (Z := Z) α γ,
          ‖x‖ = prescribedNorm chosenCofinalSystem x) ∧
        ∀ (c : ℝ) (x : weightedTreeSpace (Z := Z) α γ), (c • x).val = c • x.val) ∧
    (∀ ξ γ : Ordinal, ∀ hξγ : ξ < γ, γ ≤ α.val →
      ∀ x : weightedTreeSpace (Z := Z) α γ,
        prescribedNorm chosenCofinalSystem (treeInclusion chosenCofinalSystem hξγ.le x) ≤
          prescribedNorm chosenCofinalSystem x) ∧
    (∀ γ : Ordinal, γ ≤ α.val → ∀ u : chosenCofinalSystem.Node α,
      (chosenCofinalSystem.level u).val ≤ γ →
        @Continuous (weightedTreeSpace (Z := Z) α γ) Z
          (weightedTreeNormedAddCommGroup (Z := Z)
            α γ).toMetricSpace.toUniformSpace.toTopologicalSpace inferInstance
          (fun x ↦ nodeValue chosenCofinalSystem x.val u)) ∧
    ∀ γ : CountableOrdinal, ∀ hγ : 0 < γ.val, γ.val ≤ α.val →
      letI := beforeAddCommGroup chosenCofinalSystem (Z := Z) (α := α) (ne_of_gt hγ)
      letI := beforeModule chosenCofinalSystem (Z := Z) (α := α) (ne_of_gt hγ)
      letI := beforeProjectiveUniformity chosenCofinalSystem (Z := Z) (α := α)
        (ne_of_gt hγ)
      FrechetSpace (weightedBeforeSpace (Z := Z) α γ.val) ∧
        (beforeProjectiveUniformity chosenCofinalSystem (Z := Z) (α := α)
          (ne_of_gt hγ)).toTopologicalSpace =
            ⨅ δ : {δ : Ordinal // δ < γ.val},
              induced (beforeInclusion chosenCofinalSystem δ)
                (weightedTreeNormedAddCommGroup (Z := Z)
                  α δ.val).toMetricSpace.toUniformSpace.toTopologicalSpace := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro γ _hγα
    dsimp only
    exact ⟨weightedTree_complete α γ, weightedTree_separable α γ, weightedTree_norm α γ,
      fun c x ↦ allStage_smul_val chosenCofinalSystem γ c x⟩
  · intro ξ γ hξγ _hγα x
    exact weightedTree_inclusion_norm_le α hξγ x
  · intro γ _hγα u hu
    rw [weightedTree_topology]
    exact weightedTree_nodeContinuous α γ u hu
  · intro γ hγ _hγα
    exact ⟨weightedBefore_frechet α γ (ne_of_gt hγ),
      printed_banach_projective_topology α γ (ne_of_gt hγ)⟩

end Papers.ComplexityPolishSubgroups20261115.BanachTree
