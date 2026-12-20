module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachTreeBeforeRange
public import Mathlib.Topology.UniformSpace.UniformEmbedding

/-!
# Exact projective topology and the inherited complete uniformity

Continuity is proved for every actual lower coordinate in both directions. The
literal intersection topology is not replaced by the ambient leaf topology.
Its complete uniformity is pulled back from the actual closed product model.
Linear and locally convex transfers remain separate from these assertions.
-/

@[expose] public section

set_option autoImplicit false

namespace Papers.ComplexityPolishSubgroups20261115.BanachTree

open Set Topology TopologicalSpace
open SequenceGroups

variable (s : CofinalSystem) {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {α γ : CountableOrdinal}

/-- The zero-stage c0 coordinate with its independently defined source topology. -/
noncomputable def zeroTreeHomeomorph :
    @Homeomorph (treeSpace s (Z := Z) (α := α) 0) (DiscreteC0 (s.Leaf α) Z)
      (treeTopology s 0) inferInstance := by
  let : TopologicalSpace (treeSpace s (Z := Z) (α := α) 0) := treeTopology s 0
  exact (zeroTreeEquiv s).toHomeomorphOfIsInducing ⟨zero_treeTopology_eq_induced s⟩

/-- Every literal lower-stage coordinate is continuous for the actual initial topology. -/
theorem continuous_beforeInclusion (δ : CofinalSystem.LowerRank γ) :
    @Continuous (beforeSpace s (Z := Z) (α := α) γ.val)
      (treeSpace s (Z := Z) (α := α) δ.val) (beforeTopology s γ.val)
      (treeTopology s δ.val) (beforeInclusion s δ) := by
  let : TopologicalSpace (beforeSpace s (Z := Z) (α := α) γ.val) := beforeTopology s γ.val
  let : TopologicalSpace (treeSpace s (Z := Z) (α := α) δ.val) := treeTopology s δ.val
  exact continuous_iff_le_induced.2 (iInf_le _ δ)

theorem continuous_beforeZeroStage (hγ : γ.val ≠ 0) :
    @Continuous (beforeSpace s (Z := Z) (α := α) γ.val)
      (treeSpace s (Z := Z) (α := α) 0) (beforeTopology s γ.val)
      (treeTopology s 0) (beforeZeroStage s hγ) :=
  continuous_beforeInclusion s ⟨0, lt_of_le_of_ne zero_le hγ.symm⟩

/-- Reconstruction is continuous into the actual closed product, factor by factor. -/
theorem continuous_beforeToCompatible (hγ : γ.val ≠ 0) :
    @Continuous (beforeSpace s (Z := Z) (α := α) γ.val)
      (beforeCompatibleSubmodule s (Z := Z) (α := α) γ)
      (beforeTopology s γ.val) inferInstance (beforeToCompatible s hγ) := by
  let : TopologicalSpace (beforeSpace s (Z := Z) (α := α) γ.val) := beforeTopology s γ.val
  apply continuous_induced_rng.2
  change Continuous (fun x : beforeSpace s (Z := Z) (α := α) γ.val ↦
    (leafRepresentative s (beforeZeroStage s hγ x),
      fun δ : PositiveLowerRank γ ↦ treeToCompatible s δ.property
        (beforeInclusion s δ.val x)))
  apply Continuous.prodMk
  · let : TopologicalSpace (treeSpace s (Z := Z) (α := α) 0) := treeTopology s 0
    exact (zeroTreeHomeomorph s).continuous.comp (continuous_beforeZeroStage s hγ)
  · apply continuous_pi
    intro δ
    let : TopologicalSpace (treeSpace s (Z := Z) (α := α) δ.val.val) :=
      treeTopology s δ.val.val
    exact (treeCoordinateHomeomorph s δ.property).continuous.comp
      (continuous_beforeInclusion s δ.val)

/-- The actual leaf projection is continuous for every lower-stage source coordinate. -/
theorem continuous_compatibleToBefore :
    @Continuous (beforeCompatibleSubmodule s (Z := Z) (α := α) γ)
      (beforeSpace s (Z := Z) (α := α) γ.val) inferInstance
      (beforeTopology s γ.val) (compatibleToBefore s) := by
  change Continuous[inferInstance, beforeTopology s γ.val] (compatibleToBefore s)
  unfold beforeTopology
  apply continuous_iff_coinduced_le.2
  apply le_iInf
  rintro ⟨δ, hδlt⟩
  apply continuous_iff_coinduced_le.1
  apply continuous_induced_rng.2
  by_cases hδ : δ = 0
  · subst δ
    let : TopologicalSpace (treeSpace s (Z := Z) (α := α) 0) := treeTopology s 0
    have hc : Continuous
        (fun z : beforeCompatibleSubmodule s (Z := Z) (α := α) γ ↦
          (zeroTreeHomeomorph s).symm z.val.1) :=
      (zeroTreeHomeomorph s).symm.continuous.comp
        (continuous_fst.comp continuous_subtype_val)
    convert hc using 1
    funext z
    apply Subtype.ext
    rfl
  · let d : PositiveLowerRank γ := ⟨⟨δ, hδlt⟩, hδ⟩
    let : TopologicalSpace (treeSpace s (Z := Z) (α := α) δ) := treeTopology s δ
    have hc : Continuous
        (fun z : beforeCompatibleSubmodule s (Z := Z) (α := α) γ ↦
          (treeCoordinateHomeomorph s hδ).symm (z.val.2 d)) :=
      (treeCoordinateHomeomorph s hδ).symm.continuous.comp
        ((continuous_apply d).comp (continuous_snd.comp continuous_subtype_val))
    convert hc using 1
    funext z
    apply Subtype.ext
    funext u
    exact (z.property d u).symm

/-- The complete model and the independently defined projective source topology agree. -/
noncomputable def beforeCoordinateHomeomorph (hγ : γ.val ≠ 0) :
    @Homeomorph (beforeSpace s (Z := Z) (α := α) γ.val)
      (beforeCompatibleSubmodule s (Z := Z) (α := α) γ)
      (beforeTopology s γ.val) inferInstance := by
  let : TopologicalSpace (beforeSpace s (Z := Z) (α := α) γ.val) := beforeTopology s γ.val
  exact
    { toEquiv := beforeCoordinateEquiv s hγ
      continuous_toFun := continuous_beforeToCompatible s hγ
      continuous_invFun := continuous_compatibleToBefore s }

/-- Pull back precisely the model's inherited product uniformity. -/
@[instance_reducible]
noncomputable def beforeProjectiveUniformity (hγ : γ.val ≠ 0) :
    UniformSpace (beforeSpace s (Z := Z) (α := α) γ.val) :=
  UniformSpace.comap (beforeCoordinateEquiv s hγ) inferInstance

theorem beforeProjectiveUniformity_topology (hγ : γ.val ≠ 0) :
    (beforeProjectiveUniformity s (Z := Z) (α := α) hγ).toTopologicalSpace =
      beforeTopology s γ.val := by
  let : TopologicalSpace (beforeSpace s (Z := Z) (α := α) γ.val) := beforeTopology s γ.val
  change induced (beforeCoordinateEquiv s hγ) inferInstance = beforeTopology s γ.val
  exact (beforeCoordinateHomeomorph s hγ).isInducing.eq_induced.symm

/-- The actual complete uniformity is compatible with the exact projective source topology. -/
theorem beforeProjectiveUniformity_complete [CompleteSpace Z] (hγ : γ.val ≠ 0) :
    @CompleteSpace (beforeSpace s (Z := Z) (α := α) γ.val)
      (beforeProjectiveUniformity s hγ) := by
  let : UniformSpace (beforeSpace s (Z := Z) (α := α) γ.val) :=
    beforeProjectiveUniformity s hγ
  have hi : IsUniformInducing (beforeCoordinateEquiv s (Z := Z) (α := α) hγ) := ⟨rfl⟩
  exact (hi.completeSpace_congr (beforeCoordinateEquiv s hγ).surjective).2 inferInstance

/-- The concrete closed countable product model is Polish for the source Banach hypotheses. -/
theorem beforeCompatible_polish [CompleteSpace Z] [SeparableSpace Z] :
    PolishSpace (beforeCompatibleSubmodule s (Z := Z) (α := α) γ) := by
  have hParent : PolishSpace (BeforeCoordinates s (Z := Z) (α := α) γ) := inferInstance
  change PolishSpace
    {z : BeforeCoordinates s (Z := Z) (α := α) γ // BeforeCompatible s z}
  exact @IsClosed.polishSpace _ _ hParent _ (isClosed_beforeCompatible s γ)

theorem beforeTopology_polish [CompleteSpace Z] [SeparableSpace Z] (hγ : γ.val ≠ 0) :
    @PolishSpace (beforeSpace s (Z := Z) (α := α) γ.val) (beforeTopology s γ.val) := by
  let : TopologicalSpace (beforeSpace s (Z := Z) (α := α) γ.val) := beforeTopology s γ.val
  have hModel : PolishSpace (beforeCompatibleSubmodule s (Z := Z) (α := α) γ) :=
    beforeCompatible_polish s
  exact @Topology.IsClosedEmbedding.polishSpace _ _ _ _ hModel _
    (beforeCoordinateHomeomorph s hγ).isClosedEmbedding

end Papers.ComplexityPolishSubgroups20261115.BanachTree
