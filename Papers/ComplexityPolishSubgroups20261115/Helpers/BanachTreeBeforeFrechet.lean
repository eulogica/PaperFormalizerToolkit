module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachTreeBeforeLinear

/-!
# A transparent real Frechet structure on the exact projective intersection

Mathlib's pinned version has no FrechetSpace class. The paper-local class below
spells out its conventional meaning: a complete metrizable locally convex real
vector space with its compatible additive-group uniformity. Every field of the
actual before-space instance is supplied by a proof; none is a caller premise.
The source projective topology is identified explicitly, and separability is
proved separately. Positive gamma is the manuscript's projective-intersection case.
-/

@[expose] public section

set_option autoImplicit false

namespace Papers.ComplexityPolishSubgroups20261115.BanachTree

open Set Filter Topology TopologicalSpace
open SequenceGroups

/-- A complete metrizable locally convex real vector space with its group uniformity. -/
class FrechetSpace (E : Type*) [AddCommGroup E] [Module ℝ E] [UniformSpace E] : Prop
    extends IsUniformAddGroup E, ContinuousSMul ℝ E, CompleteSpace E,
      MetrizableSpace E, LocallyConvexSpace ℝ E

variable (s : CofinalSystem) {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {α γ : CountableOrdinal}

/-- Metrizability belongs to the actual projective topology, without a separability premise. -/
theorem beforeTopology_metrizable (hγ : γ.val ≠ 0) :
    @MetrizableSpace (beforeSpace s (Z := Z) (α := α) γ.val)
      (beforeTopology s γ.val) := by
  let : TopologicalSpace (beforeSpace s (Z := Z) (α := α) γ.val) := beforeTopology s γ.val
  have hParent : MetrizableSpace (BeforeCoordinates s (Z := Z) (α := α) γ) :=
    inferInstance
  have : MetrizableSpace (beforeCompatibleSubmodule s (Z := Z) (α := α) γ) := by
    change MetrizableSpace
      {z : BeforeCoordinates s (Z := Z) (α := α) γ // BeforeCompatible s z}
    exact @MetrizableSpace.subtype _ _ hParent _
  exact (beforeCoordinateHomeomorph s hγ).isEmbedding.metrizableSpace

/-- The inherited complete uniformity is the unique group uniformity for the source topology. -/
theorem beforeProjectiveUniformity_unique (hγ : γ.val ≠ 0)
    (u : UniformSpace (beforeSpace s (Z := Z) (α := α) γ.val)) :
    let := beforeAddCommGroup s (Z := Z) (α := α) hγ
    @IsUniformAddGroup (beforeSpace s (Z := Z) (α := α) γ.val) u inferInstance →
    u.toTopologicalSpace = beforeTopology s γ.val →
      u = beforeProjectiveUniformity s hγ := by
  let := beforeAddCommGroup s (Z := Z) (α := α) hγ
  dsimp only
  intro hu ht
  apply IsUniformAddGroup.ext hu (before_uniformAddGroup s hγ)
  rw [ht, beforeProjectiveUniformity_topology]

/-- All Frechet fields are proved for the literal intersection and its actual source topology. -/
theorem beforeFrechetSpace [CompleteSpace Z] (hγ : γ.val ≠ 0) :
    let := beforeAddCommGroup s (Z := Z) (α := α) hγ
    let := beforeModule s (Z := Z) (α := α) hγ
    let := beforeProjectiveUniformity s (Z := Z) (α := α) hγ
    FrechetSpace (beforeSpace s (Z := Z) (α := α) γ.val) := by
  let := beforeAddCommGroup s (Z := Z) (α := α) hγ
  let := beforeModule s (Z := Z) (α := α) hγ
  let : UniformSpace (beforeSpace s (Z := Z) (α := α) γ.val) :=
    beforeProjectiveUniformity s hγ
  let : TopologicalSpace (beforeSpace s (Z := Z) (α := α) γ.val) :=
    (beforeProjectiveUniformity s hγ).toTopologicalSpace
  have hsmul : @ContinuousSMul ℝ
      (beforeSpace s (Z := Z) (α := α) γ.val) inferInstance inferInstance
      (beforeProjectiveUniformity s hγ).toTopologicalSpace := by
    rw [beforeProjectiveUniformity_topology]
    exact before_continuousSMul s (Z := Z) (α := α) hγ
  have hlc : @LocallyConvexSpace ℝ
      (beforeSpace s (Z := Z) (α := α) γ.val) _ _ inferInstance inferInstance
      (beforeProjectiveUniformity s hγ).toTopologicalSpace := by
    rw [beforeProjectiveUniformity_topology]
    exact before_locallyConvex s (Z := Z) (α := α) hγ
  have hmetric : @MetrizableSpace (beforeSpace s (Z := Z) (α := α) γ.val)
      (beforeProjectiveUniformity s hγ).toTopologicalSpace := by
    rw [beforeProjectiveUniformity_topology]
    exact beforeTopology_metrizable s (Z := Z) (α := α) hγ
  exact
    { toIsUniformAddGroup := before_uniformAddGroup s hγ
      toContinuousSMul := hsmul
      toCompleteSpace := beforeProjectiveUniformity_complete s hγ
      toMetrizableSpace := hmetric
      toLocallyConvexSpace := hlc }

/-- Source separability transfers along the actual continuous inverse from the closed model. -/
theorem beforeTopology_separable [SeparableSpace Z] (hγ : γ.val ≠ 0) :
    @SeparableSpace (beforeSpace s (Z := Z) (α := α) γ.val)
      (beforeTopology s γ.val) := by
  let : TopologicalSpace (beforeSpace s (Z := Z) (α := α) γ.val) := beforeTopology s γ.val
  have : SeparableSpace (beforeCompatibleSubmodule s (Z := Z) (α := α) γ) :=
    beforeCompatibleSeparable s γ
  exact (beforeCoordinateHomeomorph s hγ).symm.surjective.denseRange.separableSpace
    (beforeCoordinateHomeomorph s hγ).symm.continuous

end Papers.ComplexityPolishSubgroups20261115.BanachTree
