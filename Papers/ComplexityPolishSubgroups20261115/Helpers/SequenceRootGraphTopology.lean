module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceStageRootTopology
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceRootPolish

/-!
# Exact root graph topology from lower-stage and actual row-model coordinates

The closed graph's stage coordinate is determined by its strict-rank coordinates
and its root uniform row. The latter is controlled by the actual row-model map.
Thus its topology is exactly initial from the lower projective coordinate and the
row model. Concrete row-length descriptions and CLI witnesses are separate steps.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem

open Set Topology TopologicalSpace
open scoped Uniformity

variable (s : CofinalSystem) {G E : Type*} [NormedCommGroup G] [NormedCommGroup E]
  {α : CountableOrdinal} (hα : α.val ≠ 0) (ρ : E →* (ℕ → G))

noncomputable def rootGraphToStage : s.rootGraphSubgroup hα ρ →*
    s.stageSubgroup (G := G) (α := α) α.val where
  toFun z := s.compatibleToStage z.val.1
  map_one' := rfl
  map_mul' _ _ := rfl

noncomputable def rootGraphToBefore : s.rootGraphSubgroup hα ρ →*
    s.beforeSubgroup (G := G) (α := α) α.val :=
  s.stageTopToBefore.comp (s.rootGraphToStage hα ρ)

def rootGraphRowProjection : s.rootGraphSubgroup hα ρ →* E where
  toFun z := z.val.2
  map_one' := rfl
  map_mul' _ _ := rfl

@[instance_reducible]
noncomputable def rootGraphLowerRowTopology :
    TopologicalSpace (s.rootGraphSubgroup hα ρ) :=
  induced (s.rootGraphToBefore hα ρ) s.beforeProjectiveTopology ⊓
    induced (s.rootGraphRowProjection hα ρ) inferInstance

theorem rootGraphToStage_rootRow (z : s.rootGraphSubgroup hα ρ) :
    s.rootRow (s.rootGraphToStage hα ρ z).val hα = ρ (s.rootGraphRowProjection hα ρ z) := by
  have hr := s.row_eq_modelRow z.val.1.val z.val.1.property (s.rootActiveNode hα)
  funext n
  exact (congrFun hr n).trans (z.property n)

theorem continuous_rootGraphToStage :
    @Continuous (s.rootGraphSubgroup hα ρ)
      (s.stageSubgroup (G := G) (α := α) α.val) inferInstance (s.stageTopology α.val)
      (s.rootGraphToStage hα ρ) := by
  let : TopologicalSpace (s.stageSubgroup (G := G) (α := α) α.val) := s.stageTopology α.val
  exact s.continuous_compatibleToStage.comp (continuous_fst.comp continuous_subtype_val)

theorem continuous_rootGraphToBefore :
    @Continuous (s.rootGraphSubgroup hα ρ)
      (s.beforeSubgroup (G := G) (α := α) α.val) inferInstance s.beforeProjectiveTopology
      (s.rootGraphToBefore hα ρ) := by
  let : TopologicalSpace (s.stageSubgroup (G := G) (α := α) α.val) := s.stageTopology α.val
  let : TopologicalSpace (s.beforeSubgroup (G := G) (α := α) α.val) :=
    s.beforeProjectiveTopology
  exact s.continuous_stageTopToBefore.comp (s.continuous_rootGraphToStage hα ρ)

theorem continuous_rootGraphRowProjection : Continuous (s.rootGraphRowProjection hα ρ) :=
  continuous_snd.comp continuous_subtype_val

theorem rootGraphTopology_eq_lower_row
    (hρ : Continuous (fun e : E ↦ UniformFun.ofFun (ρ e))) :
    (inferInstance : TopologicalSpace (s.rootGraphSubgroup hα ρ)) =
      s.rootGraphLowerRowTopology hα ρ := by
  apply le_antisymm
  · exact le_inf
      (continuous_iff_le_induced.1 (s.continuous_rootGraphToBefore hα ρ))
      (continuous_iff_le_induced.1 (s.continuous_rootGraphRowProjection hα ρ))
  · let : TopologicalSpace (s.rootGraphSubgroup hα ρ) := s.rootGraphLowerRowTopology hα ρ
    let : TopologicalSpace (s.stageSubgroup (G := G) (α := α) α.val) := s.stageTopology α.val
    let : TopologicalSpace (s.beforeSubgroup (G := G) (α := α) α.val) :=
      s.beforeProjectiveTopology
    have hb : Continuous (s.rootGraphToBefore hα ρ) :=
      continuous_iff_le_induced.2 inf_le_left
    have he : Continuous (s.rootGraphRowProjection hα ρ) :=
      continuous_iff_le_induced.2 inf_le_right
    have hs : Continuous[inferInstance, s.stageTopology α.val] (s.rootGraphToStage hα ρ) := by
      rw [s.stageTopology_eq_before_root hα]
      unfold stageBeforeRootTopology
      apply continuous_iff_coinduced_le.2
      apply le_inf
      · exact continuous_iff_coinduced_le.1 (continuous_induced_rng.2 hb)
      · apply continuous_iff_coinduced_le.1
        apply continuous_induced_rng.2
        convert hρ.comp he using 1
        funext z
        exact congrArg UniformFun.ofFun (s.rootGraphToStage_rootRow hα ρ z)
    have hc : Continuous (fun z : s.rootGraphSubgroup hα ρ ↦ z.val.1) := by
      have h := s.continuous_stageToCompatible.comp hs
      convert h using 1
      funext z
      exact ((s.stageRowHomeomorph (G := G) (α := α) (γ := α.val)).apply_symm_apply z.val.1).symm
    have hp : Continuous (fun z : s.rootGraphSubgroup hα ρ ↦ (z.val.1, z.val.2)) :=
      hc.prodMk he
    exact continuous_iff_le_induced.1 hp

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem
