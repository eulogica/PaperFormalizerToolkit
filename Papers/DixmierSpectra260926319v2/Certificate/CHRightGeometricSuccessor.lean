module

public import Papers.DixmierSpectra260926319v2.Certificate.CHStageGeometry
public import Papers.DixmierSpectra260926319v2.Certificate.CHRightSuccessorHistory
public import Papers.DixmierSpectra260926319v2.Certificate.CHQuotientEventScheduling

/-!
# The right-active geometric successor

Retain the refined topology and actual residual closure labels on the
active side. Preserve the action topology and cover on the idle side.
Each earlier active-side label remains continuous on the new residual.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set TopologicalSpace

universe u

variable {ι G J : Type*} {X Y : Type u} [Countable ι]
  [Group G] [MulAction G X] [TopologicalSpace G]
  [Group J] [MulAction J Y] [TopologicalSpace J]
  [IsTopologicalGroup J] [PolishSpace J] [SeparableSpace J] [MeasurableSpace J] [BorelSpace J]
  [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]

/-- Package the right-active successor with the exact retained topologies,
the scheduled event, and the tests inherited from its countable history. -/
theorem exists_CHRightGeometricSuccessor
    {P : BorelQuotientPresentation X} {R : BorelQuotientPresentation Y}
    (old : CHStagePackage P R) (oldGeo : CHStageGeometry (G := G) (J := J) old)
    (hOrbit : ∀ x y : Y, R.relation.r x y ↔ y ∈ MulAction.orbit J x)
    (test : MeasurableQuotientEvent R)
    (past : ι → CHStagePackage P R)
    (pastGeo : ∀ i, CHStageGeometry (G := G) (J := J) (past i))
    (toOld : ∀ i, (past i).Transition old) :
    letI : MeasurableSpace old.labels := old.measurableLabels
    letI : StandardBorelSpace old.labels := old.standardLabels
    ∃ next : CHStagePackage P R,
      letI : MeasurableSpace next.labels := next.measurableLabels
      letI : StandardBorelSpace next.labels := next.standardLabels
      ∃ geo : CHStageGeometry (G := G) (J := J) next,
        ∃ step : old.Transition next,
          geo.right.Refines oldGeo.right ∧ geo.left = oldGeo.left ∧
          Nonempty (CHActiveOrbitGeometry R
            (fun g x => (hOrbit _ _).mpr (MulAction.mem_orbit_iff.mpr ⟨g, rfl⟩))
            geo.right old.stage.right.core next.stage.right) ∧
          next.stage.right.sectionEvent ((Subtype.val : next.stage.right.core → _) ⁻¹' test.val) =
            test.val ∧
          oldGeo.RightLabelContinuous geo step ∧
          ∀ i,
            letI : MeasurableSpace (past i).labels := (past i).measurableLabels
            letI : StandardBorelSpace (past i).labels := (past i).standardLabels
            @IsClopen Y geo.right.topology (R.quotientMap ⁻¹' (past i).stage.right.core) ∧
              (pastGeo i).RightLabelContinuous geo
                (CHStagePackage.Transition.trans (past i) old next (toOld i) step) := by
  letI : TopologicalSpace Y := oldGeo.right.topology
  letI : PolishSpace Y := oldGeo.right.polish
  letI : BorelSpace Y := oldGeo.right.borel
  letI : ContinuousSMul J Y := oldGeo.right.action
  letI : MeasurableSpace old.labels := old.measurableLabels
  letI : StandardBorelSpace old.labels := old.standardLabels
  letI : TopologicalSpace old.labels := oldGeo.labelTopology
  letI : PolishSpace old.labels := oldGeo.labelPolish
  letI : BorelSpace old.labels := oldGeo.labelBorel
  let S (i : ι) := (past i).labels
  letI : ∀ i, MeasurableSpace (S i) := fun i => (past i).measurableLabels
  letI : ∀ i, StandardBorelSpace (S i) := fun i => (past i).standardLabels
  letI : ∀ i, TopologicalSpace (S i) := fun i => (pastGeo i).labelTopology
  letI : ∀ i, SecondCountableTopology (S i) := fun i => by
    letI : TopologicalSpace (S i) := (pastGeo i).labelTopology
    letI : PolishSpace (S i) := (pastGeo i).labelPolish
    infer_instance
  letI : ∀ i, BorelSpace (S i) := fun i => (pastGeo i).labelBorel
  obtain ⟨t, hLe, hPolish, hBorel, hAction, cover, hPieces, hD, stage, step, _,
      hFixed, hClosure, hCapture, hOldClopen, hOldLabel, hPast⟩ :=
    exists_CHRightSuccessor_for_countable_history_with_closure_and_capture (S := S)
      old.stage oldGeo.right.cover hOrbit test.property (fun i => (past i).stage) toOld
  let D := CHActiveClosureLabel R
    (fun g x => (hOrbit _ _).mpr (MulAction.mem_orbit_iff.mpr ⟨g, rfl⟩)) t old.stage.right.core
  letI : StandardBorelSpace D := hD
  let next := CHStagePackage.ofStage (T := D) stage
  letI : MeasurableSpace next.labels := next.measurableLabels
  letI : StandardBorelSpace next.labels := next.standardLabels
  let active : CHRetainedActionTopology J Y := ⟨t, hPolish, hBorel, hAction, cover⟩
  let geo := CHStageGeometry.ofActions next oldGeo.left active
  refine ⟨next, geo, step, ⟨hLe, hPieces⟩, rfl,
    ⟨⟨hOldClopen, MeasurableEquiv.refl D, hClosure, hCapture⟩⟩, hFixed, hOldLabel, ?_⟩
  intro i
  obtain ⟨hClopen, hContinuous, _⟩ := hPast i
  exact ⟨hClopen, hContinuous⟩

end Papers.DixmierSpectra260926319v2.Certificate

