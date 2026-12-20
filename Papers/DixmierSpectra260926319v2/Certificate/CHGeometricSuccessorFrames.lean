module

public import Papers.DixmierSpectra260926319v2.Certificate.CHLeftGeometricSuccessor
public import Papers.DixmierSpectra260926319v2.Certificate.CHRightGeometricSuccessor
public import Papers.DixmierSpectra260926319v2.Certificate.CHTransfiniteStepAssembly

/-!
# Geometric successors attached to predecessor frames

The geometric successor uses the actual stages and transitions in a
countable initial segment. Its incoming arrows compose with the strict
predecessor arrows, and its earlier-label predicates refer to those
same incoming arrows.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set TopologicalSpace

universe u

variable {I G J : Type*} [LinearOrder I] {i : I} [Countable (Set.Iio i)]
  {X Y : Type u}
  [Group G] [MulAction G X] [TopologicalSpace G]
  [Group J] [MulAction J Y] [TopologicalSpace J]
  [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
  {P : BorelQuotientPresentation X} {R : BorelQuotientPresentation Y}

local notation "Geometry" =>
  (fun (_ : I) (a : CHStagePackage P R) => CHStageGeometry (G := G) (J := J) a)

/-- Attach the left-active successor to the exact predecessor frames.
The old active closure is computed at the core of the greatest predecessor. -/
theorem exists_CHLeftGeometricSuccessorFrame
    [IsTopologicalGroup G] [PolishSpace G] [SeparableSpace G] [MeasurableSpace G] [BorelSpace G]
    (past : ∀ j, j < i → CHHistoryFrame Geometry j)
    (hPast : ∀ j (hj : j < i), CHHistoryFrame.CompatibleWith
      (fun k hk => past k (hk.trans hj)) (past j hj))
    (last : Set.Iio i) (hLast : ∀ j : Set.Iio i, j ≤ last)
    (hOrbit : ∀ x y : X, P.relation.r x y ↔ y ∈ MulAction.orbit G x)
    (test : MeasurableQuotientEvent P) :
    ∃ next : CHStagePackage P R,
      letI : MeasurableSpace next.labels := next.measurableLabels
      letI : StandardBorelSpace next.labels := next.standardLabels
      ∃ geo : CHStageGeometry (G := G) (J := J) next,
        ∃ incoming : ∀ j : Set.Iio i, (past j.val j.property).current.Transition next,
          let old := past last.val last.property
          letI : MeasurableSpace old.current.labels := old.current.measurableLabels
          letI : StandardBorelSpace old.current.labels := old.current.standardLabels
          CHHistoryFrame.CompatibleWith past (CHHistoryFrame.insertStage past next geo incoming) ∧
          geo.left.Refines old.payload.left ∧ geo.right = old.payload.right ∧
          Nonempty (CHActiveOrbitGeometry P
            (fun g x => (hOrbit _ _).mpr (MulAction.mem_orbit_iff.mpr ⟨g, rfl⟩))
            geo.left old.current.stage.left.core next.stage.left) ∧
          next.stage.left.sectionEvent ((Subtype.val : next.stage.left.core → _) ⁻¹' test.val) =
            test.val ∧
          ∀ j : Set.Iio i,
            let earlier := past j.val j.property
            letI : MeasurableSpace earlier.current.labels := earlier.current.measurableLabels
            letI : StandardBorelSpace earlier.current.labels := earlier.current.standardLabels
            @IsClopen X geo.left.topology (P.quotientMap ⁻¹' earlier.current.stage.left.core) ∧
              earlier.payload.LeftLabelContinuous geo (incoming j) := by
  let previous (j : Set.Iio i) := past j.val j.property
  obtain ⟨old, _, hRead, hComp⟩ := CHHistoryFrame.exists_coherentTransitions_of_frames
    (domain := Set.Iio i) (fun hj hk => hj.trans hk) previous (fun j => hPast j.val j.property)
  obtain ⟨next, geo, step, hRefines, hIdle, hClosure, hFix, _, hEarlier⟩ :=
    exists_CHLeftGeometricSuccessor (previous last).current (previous last).payload hOrbit test
      (fun j => (previous j).current) (fun j => (previous j).payload) (fun j => old j last (hLast j))
  let incoming (j : Set.Iio i) : (previous j).current.Transition next :=
    CHStagePackage.Transition.trans (previous j).current (previous last).current next
      (old j last (hLast j)) step
  have hIncoming (j k : Set.Iio i) (hjk : j ≤ k) :
      CHStagePackage.Transition.trans (previous j).current (previous k).current next
        (old j k hjk) (incoming k) = incoming j := by
    let a := (previous j).current
    let b := (previous k).current
    let c := (previous last).current
    change CHStagePackage.Transition.trans a b next (old j k hjk)
        (CHStagePackage.Transition.trans b c next (old k last (hLast k)) step) =
      CHStagePackage.Transition.trans a c next (old j last (hLast j)) step
    have hAssoc := @CHStageExtension.trans_assoc X Y a.labels b.labels c.labels next.labels
      _ _ _ _ a.measurableLabels a.standardLabels b.measurableLabels b.standardLabels
      c.measurableLabels c.standardLabels next.measurableLabels next.standardLabels
      P R a.stage b.stage c.stage next.stage (old j k hjk) (old k last (hLast k)) step
    exact hAssoc.symm.trans
      (congrArg (fun e => CHStagePackage.Transition.trans a c next e step)
        (hComp j k last hjk (hLast k)))
  refine ⟨next, geo, incoming, ?_, hRefines, hIdle, hClosure, hFix, hEarlier⟩
  exact CHHistoryFrame.insertStage_compatible past next geo old hRead incoming hIncoming

/-- Attach the right-active successor to the exact predecessor frames.
The old active closure is computed at the core of the greatest predecessor. -/
theorem exists_CHRightGeometricSuccessorFrame
    [IsTopologicalGroup J] [PolishSpace J] [SeparableSpace J] [MeasurableSpace J] [BorelSpace J]
    (past : ∀ j, j < i → CHHistoryFrame Geometry j)
    (hPast : ∀ j (hj : j < i), CHHistoryFrame.CompatibleWith
      (fun k hk => past k (hk.trans hj)) (past j hj))
    (last : Set.Iio i) (hLast : ∀ j : Set.Iio i, j ≤ last)
    (hOrbit : ∀ x y : Y, R.relation.r x y ↔ y ∈ MulAction.orbit J x)
    (test : MeasurableQuotientEvent R) :
    ∃ next : CHStagePackage P R,
      letI : MeasurableSpace next.labels := next.measurableLabels
      letI : StandardBorelSpace next.labels := next.standardLabels
      ∃ geo : CHStageGeometry (G := G) (J := J) next,
        ∃ incoming : ∀ j : Set.Iio i, (past j.val j.property).current.Transition next,
          let old := past last.val last.property
          letI : MeasurableSpace old.current.labels := old.current.measurableLabels
          letI : StandardBorelSpace old.current.labels := old.current.standardLabels
          CHHistoryFrame.CompatibleWith past (CHHistoryFrame.insertStage past next geo incoming) ∧
          geo.right.Refines old.payload.right ∧ geo.left = old.payload.left ∧
          Nonempty (CHActiveOrbitGeometry R
            (fun g x => (hOrbit _ _).mpr (MulAction.mem_orbit_iff.mpr ⟨g, rfl⟩))
            geo.right old.current.stage.right.core next.stage.right) ∧
          next.stage.right.sectionEvent ((Subtype.val : next.stage.right.core → _) ⁻¹' test.val) =
            test.val ∧
          ∀ j : Set.Iio i,
            let earlier := past j.val j.property
            letI : MeasurableSpace earlier.current.labels := earlier.current.measurableLabels
            letI : StandardBorelSpace earlier.current.labels := earlier.current.standardLabels
            @IsClopen Y geo.right.topology (R.quotientMap ⁻¹' earlier.current.stage.right.core) ∧
              earlier.payload.RightLabelContinuous geo (incoming j) := by
  let previous (j : Set.Iio i) := past j.val j.property
  obtain ⟨old, _, hRead, hComp⟩ := CHHistoryFrame.exists_coherentTransitions_of_frames
    (domain := Set.Iio i) (fun hj hk => hj.trans hk) previous (fun j => hPast j.val j.property)
  obtain ⟨next, geo, step, hRefines, hIdle, hClosure, hFix, _, hEarlier⟩ :=
    exists_CHRightGeometricSuccessor (previous last).current (previous last).payload hOrbit test
      (fun j => (previous j).current) (fun j => (previous j).payload) (fun j => old j last (hLast j))
  let incoming (j : Set.Iio i) : (previous j).current.Transition next :=
    CHStagePackage.Transition.trans (previous j).current (previous last).current next
      (old j last (hLast j)) step
  have hIncoming (j k : Set.Iio i) (hjk : j ≤ k) :
      CHStagePackage.Transition.trans (previous j).current (previous k).current next
        (old j k hjk) (incoming k) = incoming j := by
    let a := (previous j).current
    let b := (previous k).current
    let c := (previous last).current
    change CHStagePackage.Transition.trans a b next (old j k hjk)
        (CHStagePackage.Transition.trans b c next (old k last (hLast k)) step) =
      CHStagePackage.Transition.trans a c next (old j last (hLast j)) step
    have hAssoc := @CHStageExtension.trans_assoc X Y a.labels b.labels c.labels next.labels
      _ _ _ _ a.measurableLabels a.standardLabels b.measurableLabels b.standardLabels
      c.measurableLabels c.standardLabels next.measurableLabels next.standardLabels
      P R a.stage b.stage c.stage next.stage (old j k hjk) (old k last (hLast k)) step
    exact hAssoc.symm.trans
      (congrArg (fun e => CHStagePackage.Transition.trans a c next e step)
        (hComp j k last hjk (hLast k)))
  refine ⟨next, geo, incoming, ?_, hRefines, hIdle, hClosure, hFix, hEarlier⟩
  exact CHHistoryFrame.insertStage_compatible past next geo old hRead incoming hIncoming

end Papers.DixmierSpectra260926319v2.Certificate
