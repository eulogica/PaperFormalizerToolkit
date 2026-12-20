module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceBeforeModel
public import Mathlib.Topology.UniformSpace.UniformEmbedding

/-!
# The exact lower-stage projective topology and its complete compatible uniformity

The initial topology uses the actual ambient leaf inclusion and every lower-stage
inclusion. The actual closed product model is homeomorphic to that carrier with
this topology. Pulling back its inherited uniformity gives a complete compatible
uniformity. Invariance/CLI and the strict-level q_u comparison remain separate.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem

open Set Topology TopologicalSpace

variable (s : CofinalSystem) {G : Type*} [CommGroup G] [MetricSpace G]
  [IsTopologicalGroup G] {α γ : CountableOrdinal}

/-- The actual inclusion of the literal intersection into any lower stage. -/
def beforeInclusion (δ : LowerRank γ) :
    s.beforeSubgroup (G := G) (α := α) γ.val →* s.stageSubgroup (G := G) (α := α) δ.val where
  toFun x := ⟨x.val, (s.mem_stageSubgroup x.val δ.val).2
    ((s.mem_beforeCarrier_iff x.val γ.val).1
      ((s.mem_beforeSubgroup x.val γ.val).1 x.property) δ.val δ.property)⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- A literal intersection element determines its actual compatible lower-stage models. -/
noncomputable def beforeToProjective
    (x : s.beforeSubgroup (G := G) (α := α) γ.val) :
    s.beforeProjectiveGroup (G := G) (α := α) (γ := γ) :=
  ⟨(x.val, fun δ ↦ s.stageToCompatible (s.beforeInclusion (G := G) (α := α) δ x)), fun _ ↦ rfl⟩

/-- The common ambient coordinate, proved to lie in the literal intersection subgroup. -/
noncomputable def projectiveToBefore
    (z : s.beforeProjectiveGroup (G := G) (α := α) (γ := γ)) :
    s.beforeSubgroup (G := G) (α := α) γ.val :=
  by
    refine ⟨s.beforeProjection z, (s.mem_beforeSubgroup _ γ.val).2 ?_⟩
    rw [← s.range_beforeProjection (G := G) (α := α) (γ := γ)]
    exact ⟨z, rfl⟩

/-- The genuine projective topology of all lower-stage inclusions and the ambient leaves. -/
@[instance_reducible]
noncomputable def beforeProjectiveTopology :
    TopologicalSpace (s.beforeSubgroup (G := G) (α := α) γ.val) :=
  induced (fun x : s.beforeSubgroup (G := G) (α := α) γ.val ↦ x.val) inferInstance ⊓
    ⨅ δ : LowerRank γ, induced (s.beforeInclusion (G := G) (α := α) δ)
      (s.stageTopology (G := G) (α := α) δ.val)

theorem continuous_beforeAmbient :
    @Continuous (s.beforeSubgroup (G := G) (α := α) γ.val) (s.Ambient α G)
      s.beforeProjectiveTopology inferInstance (fun x ↦ x.val) :=
  continuous_iff_le_induced.2 inf_le_left

theorem continuous_beforeInclusion (δ : LowerRank γ) :
    @Continuous (s.beforeSubgroup (G := G) (α := α) γ.val) (s.stageSubgroup (G := G) (α := α) δ.val)
      s.beforeProjectiveTopology (s.stageTopology (G := G) (α := α) δ.val)
      (s.beforeInclusion (G := G) (α := α) δ) :=
  continuous_iff_le_induced.2 (inf_le_right.trans (iInf_le _ δ))

theorem continuous_beforeToProjective :
    @Continuous (s.beforeSubgroup (G := G) (α := α) γ.val)
      (s.beforeProjectiveGroup (G := G) (α := α) (γ := γ))
      s.beforeProjectiveTopology inferInstance s.beforeToProjective := by
  let : TopologicalSpace (s.beforeSubgroup (G := G) (α := α) γ.val) :=
    s.beforeProjectiveTopology
  apply continuous_induced_rng.2
  change Continuous (fun x : s.beforeSubgroup (G := G) (α := α) γ.val ↦
    (x.val, fun δ : LowerRank γ ↦ s.stageToCompatible (s.beforeInclusion (G := G) (α := α) δ x)))
  apply Continuous.prodMk s.continuous_beforeAmbient
  apply continuous_pi
  intro δ
  let : TopologicalSpace (s.stageSubgroup (G := G) (α := α) δ.val) :=
    s.stageTopology (G := G) (α := α) δ.val
  exact s.continuous_stageToCompatible.comp (s.continuous_beforeInclusion δ)

theorem continuous_projectiveToBefore :
    @Continuous (s.beforeProjectiveGroup (G := G) (α := α) (γ := γ))
      (s.beforeSubgroup (G := G) (α := α) γ.val) inferInstance
      s.beforeProjectiveTopology s.projectiveToBefore := by
  change Continuous[inferInstance, s.beforeProjectiveTopology] s.projectiveToBefore
  unfold beforeProjectiveTopology
  apply continuous_iff_coinduced_le.2
  apply le_inf
  · apply continuous_iff_coinduced_le.1
    apply continuous_induced_rng.2
    exact s.continuous_beforeProjection
  · apply le_iInf
    intro δ
    apply continuous_iff_coinduced_le.1
    apply continuous_induced_rng.2
    let : TopologicalSpace (s.stageSubgroup (G := G) (α := α) δ.val) :=
      s.stageTopology (G := G) (α := α) δ.val
    have hc : Continuous
        (fun z : s.beforeProjectiveGroup (G := G) (α := α) (γ := γ) ↦
          s.compatibleToStage (z.val.2 δ)) :=
      s.continuous_compatibleToStage.comp
        ((continuous_apply δ).comp (continuous_snd.comp continuous_subtype_val))
    convert hc using 1
    funext z
    apply Subtype.ext
    exact (z.property δ).symm

/-- Exact carrier correspondence with both continuity directions proved. -/
noncomputable def beforeProjectiveHomeomorph :
    @Homeomorph (s.beforeSubgroup (G := G) (α := α) γ.val)
      (s.beforeProjectiveGroup (G := G) (α := α) (γ := γ))
      s.beforeProjectiveTopology inferInstance := by
  let : TopologicalSpace (s.beforeSubgroup (G := G) (α := α) γ.val) :=
    s.beforeProjectiveTopology
  exact
    { toEquiv :=
        { toFun := s.beforeToProjective
          invFun := s.projectiveToBefore
          left_inv := fun _ ↦ Subtype.ext rfl
          right_inv := fun z ↦ s.beforeProjection_injective (by rfl) }
      continuous_toFun := s.continuous_beforeToProjective
      continuous_invFun := s.continuous_projectiveToBefore }

theorem beforeProjectiveTopology_polish [CompleteSpace G] [SecondCountableTopology G] :
    @PolishSpace (s.beforeSubgroup (G := G) (α := α) γ.val)
      s.beforeProjectiveTopology := by
  let : TopologicalSpace (s.beforeSubgroup (G := G) (α := α) γ.val) :=
    s.beforeProjectiveTopology
  exact s.beforeProjectiveHomeomorph.isClosedEmbedding.polishSpace

noncomputable def beforeToProjectiveHom :
    s.beforeSubgroup (G := G) (α := α) γ.val →*
      s.beforeProjectiveGroup (G := G) (α := α) (γ := γ) where
  toFun := s.beforeToProjective
  map_one' := s.beforeProjection_injective (by rfl)
  map_mul' _ _ := s.beforeProjection_injective (by rfl)

theorem beforeProjectiveTopology_topologicalGroup :
    @IsTopologicalGroup (s.beforeSubgroup (G := G) (α := α) γ.val)
      s.beforeProjectiveTopology inferInstance := by
  let : TopologicalSpace (s.beforeSubgroup (G := G) (α := α) γ.val) :=
    s.beforeProjectiveTopology
  exact Topology.IsInducing.topologicalGroup s.beforeToProjectiveHom
    s.beforeProjectiveHomeomorph.isInducing

/-- The pullback of the actual inherited product uniformity, not a new metric choice. -/
@[instance_reducible]
noncomputable def beforeProjectiveUniformity :
    UniformSpace (s.beforeSubgroup (G := G) (α := α) γ.val) :=
  UniformSpace.comap s.beforeToProjective inferInstance

theorem beforeProjectiveUniformity_topology :
    (s.beforeProjectiveUniformity (G := G) (α := α) (γ := γ)).toTopologicalSpace =
      s.beforeProjectiveTopology := by
  let : TopologicalSpace (s.beforeSubgroup (G := G) (α := α) γ.val) :=
    s.beforeProjectiveTopology
  change induced (s.beforeToProjective (G := G) (α := α) (γ := γ)) inferInstance =
    s.beforeProjectiveTopology
  exact s.beforeProjectiveHomeomorph.isInducing.eq_induced.symm

/-- Completeness transfers through the actual bijective uniformly inducing reconstruction. -/
theorem beforeProjectiveUniformity_complete [CompleteSpace G] :
    @CompleteSpace (s.beforeSubgroup (G := G) (α := α) γ.val)
      s.beforeProjectiveUniformity := by
  let : UniformSpace (s.beforeSubgroup (G := G) (α := α) γ.val) :=
    s.beforeProjectiveUniformity
  have hi : IsUniformInducing
      (s.beforeToProjective (G := G) (α := α) (γ := γ)) := ⟨rfl⟩
  have hs : Function.Surjective
      (s.beforeToProjective (G := G) (α := α) (γ := γ)) := by
    intro z
    refine ⟨s.projectiveToBefore z, ?_⟩
    apply s.beforeProjection_injective
    rfl
  exact (hi.completeSpace_congr hs).2 inferInstance

end Papers.ComplexityPolishSubgroups20261115.SequenceGroups.CofinalSystem
