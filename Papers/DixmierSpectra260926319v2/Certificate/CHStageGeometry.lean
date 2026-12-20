module

public import Papers.DixmierSpectra260926319v2.Certificate.CHTransfiniteHistory
public import Papers.DixmierSpectra260926319v2.Certificate.CHActiveClosureHistoryPath

/-!
# Geometry retained by a stage of the CH construction

The retained Polish action topology includes its fixed closed cover.
The label presents the same measurable space as a compatible Polish
topology. An active step also records the actual closure coordinate
on the enlarged residual and the orbit locus captured by its core.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set TopologicalSpace

universe u

/-- A Polish action topology on the unchanged measurable presentation,
with its closed covering pieces. -/
structure CHRetainedActionTopology (G X : Type*) [Group G] [MulAction G X]
    [tG : TopologicalSpace G] [mX : MeasurableSpace X] where
  topology : TopologicalSpace X
  polish : @PolishSpace X topology
  borel : @BorelSpace X topology mX
  action : @ContinuousSMul G X (inferInstance : SMul G X) tG topology
  cover : @ClosedOrbitCover G X _ _ topology

namespace CHRetainedActionTopology

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace G] [MeasurableSpace X]

/-- Regard the present topology and cover as retained action data. -/
def ofCover [TopologicalSpace X] [PolishSpace X] [BorelSpace X] [ContinuousSMul G X]
    (cover : ClosedOrbitCover G X) : CHRetainedActionTopology G X :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, cover⟩

/-- The next topology is finer and uses the same covering pieces. -/
def Refines (next old : CHRetainedActionTopology G X) : Prop :=
  next.topology ≤ old.topology ∧
    @ClosedOrbitCover.piece G X _ _ next.topology next.cover =
      @ClosedOrbitCover.piece G X _ _ old.topology old.cover

theorem refines_refl (a : CHRetainedActionTopology G X) : a.Refines a :=
  ⟨le_rfl, rfl⟩

theorem Refines.trans {a b c : CHRetainedActionTopology G X}
    (hab : a.Refines b) (hbc : b.Refines c) : a.Refines c :=
  ⟨hab.1.trans hbc.1, hab.2.trans hbc.2⟩

end CHRetainedActionTopology

namespace CHStagePackage

variable {X Y : Type u} [MeasurableSpace X] [StandardBorelSpace X]
  [MeasurableSpace Y] [StandardBorelSpace Y]
  {P : BorelQuotientPresentation X} {R : BorelQuotientPresentation Y}

/-- Package a particular measurable quotient stage with its own label
dictionary. -/
def ofStage {T : Type u} [MeasurableSpace T] [StandardBorelSpace T]
    (s : CHQuotientStage (T := T) P R) : CHStagePackage P R :=
  ⟨T, inferInstance, inferInstance, s⟩

end CHStagePackage

section StageGeometry

variable {G J : Type*} {X Y : Type u}
  [Group G] [MulAction G X] [TopologicalSpace G]
  [Group J] [MulAction J Y] [TopologicalSpace J]
  [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
  {P : BorelQuotientPresentation X} {R : BorelQuotientPresentation Y}

/-- The two retained action topologies and a fixed compatible Polish
topology of the common label space. Earlier label tests use this topology. -/
structure CHStageGeometry (a : CHStagePackage P R) where
  left : CHRetainedActionTopology G X
  right : CHRetainedActionTopology J Y
  labelTopology : TopologicalSpace a.labels
  labelPolish : @PolishSpace a.labels labelTopology
  labelBorel : @BorelSpace a.labels labelTopology a.measurableLabels

/-- Choose a compatible label topology while keeping both supplied
action topologies and covering pieces. -/
noncomputable def CHStageGeometry.ofActions (a : CHStagePackage P R)
    (left : CHRetainedActionTopology G X) (right : CHRetainedActionTopology J Y) :
    CHStageGeometry (G := G) (J := J) a := by
  letI : MeasurableSpace a.labels := a.measurableLabels
  let t : TopologicalSpace a.labels := Classical.choose a.standardLabels.polish
  have ht := Classical.choose_spec a.standardLabels.polish
  exact ⟨left, right, t, ht.2, ht.1⟩

/-- The previous left label is continuous on the new left residual. -/
def CHStageGeometry.LeftLabelContinuous {a b : CHStagePackage P R}
    (old : CHStageGeometry (G := G) (J := J) a)
    (next : CHStageGeometry (G := G) (J := J) b) (move : a.Transition b) : Prop :=
  letI : MeasurableSpace a.labels := a.measurableLabels
  letI : StandardBorelSpace a.labels := a.standardLabels
  letI : MeasurableSpace b.labels := b.measurableLabels
  letI : StandardBorelSpace b.labels := b.standardLabels
  @Continuous (P.quotientMap ⁻¹' b.stage.left.coreᶜ : Set X) a.labels
    (TopologicalSpace.induced
      (Subtype.val : (P.quotientMap ⁻¹' b.stage.left.coreᶜ : Set X) → X) next.left.topology)
    old.labelTopology
    (fun x => a.stage.left.label
      ⟨P.quotientMap x.val, fun h => x.property (move.left_le h)⟩)

/-- The previous right label is continuous on the new right residual. -/
def CHStageGeometry.RightLabelContinuous {a b : CHStagePackage P R}
    (old : CHStageGeometry (G := G) (J := J) a)
    (next : CHStageGeometry (G := G) (J := J) b) (move : a.Transition b) : Prop :=
  letI : MeasurableSpace a.labels := a.measurableLabels
  letI : StandardBorelSpace a.labels := a.standardLabels
  letI : MeasurableSpace b.labels := b.measurableLabels
  letI : StandardBorelSpace b.labels := b.standardLabels
  @Continuous (R.quotientMap ⁻¹' b.stage.right.coreᶜ : Set Y) a.labels
    (TopologicalSpace.induced
      (Subtype.val : (R.quotientMap ⁻¹' b.stage.right.coreᶜ : Set Y) → Y) next.right.topology)
    old.labelTopology
    (fun x => a.stage.right.label
      ⟨R.quotientMap x.val, fun h => x.property (move.right_le h)⟩)

end StageGeometry

section ActiveGeometry

variable {G X T : Type*} [Group G] [MulAction G X] [TopologicalSpace G]
  [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace T] [StandardBorelSpace T]

/-- On the active side the new labels give the good closures computed on
the old clopen residual. The entire locally closed locus is captured by
the new core. -/
structure CHActiveOrbitGeometry (P : BorelQuotientPresentation X)
    (hSmul : ∀ (g : G) (x : X), P.relation.r x (g • x))
    (retained : CHRetainedActionTopology G X) (oldCore : Set (Quotient P.relation))
    (next : CHQuotientSide (T := T) P) where
  oldCoreClopen : @IsClopen X retained.topology (P.quotientMap ⁻¹' oldCore)
  closureEquiv : T ≃ᵐ CHActiveClosureLabel P hSmul retained.topology oldCore
  labelClosure :
    let U := activeResidualSubMulAction P oldCore hSmul
    ∀ (x : U) (hx : P.quotientMap x.val ∈ next.coreᶜ),
      (closureEquiv (next.label ⟨P.quotientMap x.val, hx⟩)).val =
        @closure U (TopologicalSpace.induced (Subtype.val : U → X) retained.topology)
          (MulAction.orbit G x)
  locallyClosedCapture :
    ∀ x : X, x ∈ @locallyClosedOrbitLocus G X _ _ retained.topology →
      P.quotientMap x ∈ next.core

end ActiveGeometry

end Papers.DixmierSpectra260926319v2.Certificate
