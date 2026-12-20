module

public import Papers.DixmierSpectra260926319v2.Certificate.CHStageGeometry
public import Papers.DixmierSpectra260926319v2.Certificate.CountableSuccessorHistory
public import Papers.DixmierSpectra260926319v2.Certificate.CHQuotientEventScheduling

/-!
# The left-active geometric successor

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
  [IsTopologicalGroup G] [PolishSpace G] [SeparableSpace G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]

/-- Package the left-active successor with the exact retained topologies,
the scheduled event, and the tests inherited from its countable history. -/
theorem exists_CHLeftGeometricSuccessor
    {P : BorelQuotientPresentation X} {R : BorelQuotientPresentation Y}
    (old : CHStagePackage P R) (oldGeo : CHStageGeometry (G := G) (J := J) old)
    (hOrbit : ∀ x y : X, P.relation.r x y ↔ y ∈ MulAction.orbit G x)
    (test : MeasurableQuotientEvent P)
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
          geo.left.Refines oldGeo.left ∧ geo.right = oldGeo.right ∧
          Nonempty (CHActiveOrbitGeometry P
            (fun g x => (hOrbit _ _).mpr (MulAction.mem_orbit_iff.mpr ⟨g, rfl⟩))
            geo.left old.stage.left.core next.stage.left) ∧
          next.stage.left.sectionEvent ((Subtype.val : next.stage.left.core → _) ⁻¹' test.val) =
            test.val ∧
          oldGeo.LeftLabelContinuous geo step ∧
          ∀ i,
            letI : MeasurableSpace (past i).labels := (past i).measurableLabels
            letI : StandardBorelSpace (past i).labels := (past i).standardLabels
            @IsClopen X geo.left.topology (P.quotientMap ⁻¹' (past i).stage.left.core) ∧
              (pastGeo i).LeftLabelContinuous geo
                (CHStagePackage.Transition.trans (past i) old next (toOld i) step) := by
  letI : TopologicalSpace X := oldGeo.left.topology
  letI : PolishSpace X := oldGeo.left.polish
  letI : BorelSpace X := oldGeo.left.borel
  letI : ContinuousSMul G X := oldGeo.left.action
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
    exists_CHSuccessor_for_countable_history_with_closure_and_capture (S := S)
      old.stage oldGeo.left.cover hOrbit test.property (fun i => (past i).stage) toOld
  let D := CHActiveClosureLabel P
    (fun g x => (hOrbit _ _).mpr (MulAction.mem_orbit_iff.mpr ⟨g, rfl⟩)) t old.stage.left.core
  letI : StandardBorelSpace D := hD
  let next := CHStagePackage.ofStage (T := D) stage
  letI : MeasurableSpace next.labels := next.measurableLabels
  letI : StandardBorelSpace next.labels := next.standardLabels
  let active : CHRetainedActionTopology G X := ⟨t, hPolish, hBorel, hAction, cover⟩
  let geo := CHStageGeometry.ofActions next active oldGeo.right
  refine ⟨next, geo, step, ⟨hLe, hPieces⟩, rfl,
    ⟨⟨hOldClopen, MeasurableEquiv.refl D, hClosure, hCapture⟩⟩, hFixed, hOldLabel, ?_⟩
  intro i
  obtain ⟨hClopen, hContinuous, _⟩ := hPast i
  exact ⟨hClopen, hContinuous⟩

end Papers.DixmierSpectra260926319v2.Certificate

