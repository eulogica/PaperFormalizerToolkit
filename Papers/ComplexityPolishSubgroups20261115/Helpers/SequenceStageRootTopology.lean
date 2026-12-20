module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceRootRank
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceBeforePseudolengthTopology

/-!
# Exact top-stage topology as lower-stage coordinates plus the root row

The full-height node is uniquely the actual root. Thus the source initial topology
at the top stage splits into the already proved strict-rank projective topology
and the root's actual uniform row. No topology identity is an input hypothesis.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem

open Set Topology TopologicalSpace
open scoped Uniformity

variable (s : CofinalSystem) {G : Type*} [CommGroup G] [MetricSpace G]
  [IsTopologicalGroup G] {α : CountableOrdinal} (hα : α.val ≠ 0)

def stageTopToBefore : s.stageSubgroup (G := G) (α := α) α.val →*
    s.beforeSubgroup (G := G) (α := α) α.val where
  toFun x := ⟨x.val, (s.mem_beforeSubgroup x.val α.val).2
    (s.stageCarrier_subset_before α.val x.property)⟩
  map_one' := rfl
  map_mul' _ _ := rfl

@[instance_reducible]
noncomputable def stageBeforeRootTopology :
    TopologicalSpace (s.stageSubgroup (G := G) (α := α) α.val) :=
  induced (s.stageTopToBefore (G := G) (α := α))
    (s.beforeProjectiveTopology (G := G) (α := α) (γ := α)) ⊓
    induced (fun x : s.stageSubgroup (G := G) (α := α) α.val ↦
      UniformFun.ofFun (s.rootRow x.val hα)) inferInstance

theorem continuous_stageTopToBefore :
    @Continuous (s.stageSubgroup (G := G) (α := α) α.val)
      (s.beforeSubgroup (G := G) (α := α) α.val) (s.stageTopology α.val)
      s.beforeProjectiveTopology s.stageTopToBefore := by
  let : TopologicalSpace (s.stageSubgroup (G := G) (α := α) α.val) := s.stageTopology α.val
  rw [← s.beforeUniformRowTopology_eq_projective]
  unfold beforeUniformRowTopology
  apply continuous_iff_coinduced_le.2
  apply le_inf
  · apply le_iInf
    intro z
    apply continuous_iff_coinduced_le.1
    apply continuous_induced_rng.2
    exact s.continuous_stageLeaf z
  · apply le_iInf
    intro u
    apply continuous_iff_coinduced_le.1
    apply continuous_induced_rng.2
    exact s.continuous_stageRow ⟨u.val, u.property.1, u.property.2.le⟩

theorem stageTopology_eq_before_root :
    s.stageTopology (G := G) (α := α) α.val = s.stageBeforeRootTopology hα := by
  apply le_antisymm
  · let : TopologicalSpace (s.stageSubgroup (G := G) (α := α) α.val) := s.stageTopology α.val
    apply le_inf
    · let : TopologicalSpace (s.beforeSubgroup (G := G) (α := α) α.val) :=
        s.beforeProjectiveTopology
      exact continuous_iff_le_induced.1 s.continuous_stageTopToBefore
    · exact continuous_iff_le_induced.1 (s.continuous_stageRow (s.rootActiveNode hα))
  · let : TopologicalSpace (s.stageSubgroup (G := G) (α := α) α.val) :=
      s.stageBeforeRootTopology hα
    let : TopologicalSpace (s.beforeSubgroup (G := G) (α := α) α.val) :=
      s.beforeProjectiveTopology
    have hb : Continuous (s.stageTopToBefore (G := G) (α := α)) :=
      continuous_iff_le_induced.2 inf_le_left
    have hr : Continuous (fun x : s.stageSubgroup (G := G) (α := α) α.val ↦
        UniformFun.ofFun (s.rootRow x.val hα)) := continuous_iff_le_induced.2 inf_le_right
    apply le_inf
    · apply le_iInf
      intro z
      exact continuous_iff_le_induced.1
        (((continuous_apply z).comp s.continuous_beforeAmbient).comp hb)
    · apply le_iInf
      rintro ⟨u, hu, hle⟩
      apply continuous_iff_le_induced.1
      by_cases hlt : (s.level u).val < α.val
      · have hrow := s.continuous_beforeUniformRow
          (G := G) (α := α) (γ := α) ⟨u, hu, hlt⟩
        rw [s.beforeUniformRowTopology_eq_projective] at hrow
        exact hrow.comp hb
      · have hur := (s.nodeLevel_eq_height_iff_root u).1
          (le_antisymm hle (le_of_not_gt hlt))
        subst u
        exact hr

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem
