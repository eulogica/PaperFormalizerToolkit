module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachTreeApproximation

@[expose] public section

set_option autoImplicit false

namespace Papers.ComplexityPolishSubgroups20261115.BanachTree

open Filter Set TopologicalSpace
open scoped Topology
open SequenceGroups

variable (s : CofinalSystem) {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {α : CountableOrdinal}

/-- Include an actual stage in the intersection of all earlier stages. -/
def treeIntoBefore {γ δ : Ordinal} (hγδ : γ ≤ δ)
    (x : treeSpace s (Z := Z) (α := α) δ) : beforeSpace s (Z := Z) (α := α) γ :=
  ⟨x.val, fun _ hξ => (treeInclusion s (hξ.le.trans hγδ) x).property⟩

theorem continuous_treeInclusion {ξ γ : Ordinal} (hξγ : ξ ≤ γ) :
    @Continuous (treeSpace s (Z := Z) (α := α) γ) (treeSpace s (Z := Z) (α := α) ξ)
      (treeTopology s γ) (treeTopology s ξ) (treeInclusion s hξγ) := by
  let := allStageNormedAddCommGroup s (Z := Z) (α := α) γ
  let := allStageNormedAddCommGroup s (Z := Z) (α := α) ξ
  rw [← allStage_topology s γ, ← allStage_topology s ξ]
  apply Metric.continuous_iff.2
  intro x ε hε
  refine ⟨ε, hε, fun y hy => ?_⟩
  rw [allStage_dist_eq_difference] at *
  rcases hξγ.eq_or_lt with he | hlt
  · subst γ
    exact hy
  · have he : differenceTree s (treeInclusion s hξγ y) (treeInclusion s hξγ x) =
        treeInclusion s hξγ (differenceTree s y x) := Subtype.ext rfl
    rw [he]
    exact (prescribedNorm_inclusion_le s hlt _).trans_lt hy

/-- Each neighborhood in the projective topology contains a ball from one earlier stage. -/
theorem before_mem_nhds_contains_ball {γ : Ordinal} (hγ : 0 < γ)
    (x : beforeSpace s (Z := Z) (α := α) γ) {U : Set (beforeSpace s (Z := Z) (α := α) γ)}
    (hU : U ∈ @nhds _ (beforeTopology s γ) x) :
    ∃ (ξ : {ξ : Ordinal // ξ < γ}) (ε : ℝ), 0 < ε ∧
      (∀ y : beforeSpace s (Z := Z) (α := α) γ,
        prescribedNorm s (differenceTree s (beforeInclusion s ξ x) (beforeInclusion s ξ y)) < ε →
        y ∈ U) := by
  let I := {ξ : Ordinal // ξ < γ}
  let tp (ξ : I) := induced (beforeInclusion s (Z := Z) (α := α) ξ) (treeTopology s ξ.val)
  let : Nonempty I := ⟨⟨0, hγ⟩⟩
  have hMono {i j : I} (hij : i ≤ j) : tp j ≤ tp i := by
    have hc := continuous_treeInclusion (Z := Z) (α := α) s (show i.val ≤ j.val from hij)
    calc
      tp j ≤ induced (beforeInclusion s j) (induced (treeInclusion s hij) (treeTopology s i.val)) :=
        induced_mono hc.le_induced
      _ = tp i := by rw [induced_compose]; rfl
  have hDirected : Directed (· ≥ ·) (fun i : I ↦ @nhds _ (tp i) x) := by
    intro i j
    rcases le_total i j with hij | hji
    · exact ⟨j, nhds_mono (hMono hij), le_rfl⟩
    · exact ⟨i, le_rfl, nhds_mono (hMono hji)⟩
  change U ∈ @nhds _ (⨅ ξ : I, tp ξ) x at hU
  rw [nhds_iInf] at hU
  obtain ⟨ξ, hξ⟩ := (Filter.mem_iInf_of_directed hDirected U).mp hU
  let m := allStageNormedAddCommGroup s (Z := Z) (α := α) ξ.val
  let := m
  have hξ' : U ∈ Filter.comap (beforeInclusion s ξ)
      (@nhds _ m.toMetricSpace.toUniformSpace.toTopologicalSpace (beforeInclusion s ξ x)) := by
    rw [show m.toMetricSpace.toUniformSpace.toTopologicalSpace = treeTopology s ξ.val from
      allStage_topology s ξ.val]
    simpa only [tp, nhds_induced] using hξ
  obtain ⟨D, hD, hDU⟩ := Filter.mem_comap.mp hξ'
  obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp hD
  refine ⟨ξ, ε, hε, fun y hy => hDU (hBall ?_)⟩
  rw [Metric.mem_ball, dist_comm, allStage_dist_eq_difference]
  exact hy

/-- Closed balls of the higher stage approximate the corresponding earlier-stage ball. -/
theorem treeBall_subset_closure {γ : Ordinal} (hγ : 0 < γ) (hγα : γ ≤ α.val) {r : ℝ}
    (x : treeSpace s (Z := Z) (α := α) γ) (hx : prescribedNorm s x ≤ r) :
    treeIntoBefore s le_rfl x ∈ @closure _ (beforeTopology s γ)
      (treeIntoBefore s hγα '' {z | prescribedNorm s z ≤ r}) := by
  let : TopologicalSpace (beforeSpace s (Z := Z) (α := α) γ) := beforeTopology s γ
  apply mem_closure_iff.2
  intro U hU hxU
  obtain ⟨ξ, ε, hε, hsmall⟩ := before_mem_nhds_contains_ball s hγ _ (hU.mem_nhds hxU)
  obtain ⟨F, hF, herr⟩ :=
    exists_truncation_error_le s (treeInclusion s ξ.property.le x) (half_pos hε)
  have hFγ : ∀ v ∈ F, (s.level v).val ≤ γ := fun v hv => (hF v hv).trans ξ.property.le
  let z := truncatedTree s F x hFγ α.val
  have hz : prescribedNorm s z ≤ r :=
    (prescribedNorm_truncated_top_le s hγ hγα F x
      (fun v hv => (hF v hv).trans_lt ξ.property)).trans hx
  refine ⟨treeIntoBefore s hγα z, hsmall _ ?_, ⟨z, hz, rfl⟩⟩
  have hzξ : beforeInclusion s ξ (treeIntoBefore s hγα z) =
      truncatedTree s F (treeInclusion s ξ.property.le x) hF ξ.val := Subtype.ext rfl
  rw [hzξ]
  exact herr.trans_lt (half_lt_self hε)

/-- Lemma 11.7 for the fixed tree family of the manuscript. -/
-- @node: lem:lem-printed-density-balls
lemma printed_density_balls [CompleteSpace Z] [SeparableSpace Z] [Nontrivial Z]
    (α : CountableOrdinal) (_hα : 0 < α.val) :
    (∀ γ : Ordinal, ∀ hγα : γ < α.val,
      @DenseRange (weightedTreeSpace (Z := Z) α γ) (treeTopology chosenCofinalSystem γ)
        (weightedTreeSpace (Z := Z) α α.val) (treeInclusion chosenCofinalSystem hγα.le)) ∧
    ∀ (γ : Ordinal) (_hγ : 0 < γ) (hγα : γ < α.val) (r : ℝ), 0 < r →
      ∀ x : weightedTreeSpace (Z := Z) α γ, prescribedNorm chosenCofinalSystem x ≤ r →
        treeIntoBefore chosenCofinalSystem le_rfl x ∈
          @closure _ (beforeTopology chosenCofinalSystem γ)
            (treeIntoBefore chosenCofinalSystem hγα.le '' {z | prescribedNorm chosenCofinalSystem z ≤ r}) := by
  refine ⟨?_, fun _ hγ hγα _ _ x hx => treeBall_subset_closure chosenCofinalSystem hγ hγα.le x hx⟩
  intro γ hγα
  rw [← allStage_topology chosenCofinalSystem γ]
  exact denseRange_treeInclusion chosenCofinalSystem hγα.le

end Papers.ComplexityPolishSubgroups20261115.BanachTree
