module

public import Papers.DixmierSpectra260926319v2.Certificate.CHOrdinalInitialSegments
public import Papers.DixmierSpectra260926319v2.Certificate.CHGeometricOrdinalLimitFrame
public import Papers.DixmierSpectra260926319v2.Certificate.CHGeometricSuccessorFrames
public import Papers.DixmierSpectra260926319v2.Certificate.CHQuotientFromLocalExtensions

/-!
# Extending the geometric invariant at an ordinal successor
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set TopologicalSpace

universe u

variable {G J X Y : Type u}
  [Group G] [Group J] [MulAction G X] [MulAction J Y]
  [TopologicalSpace G] [TopologicalSpace J] [IsTopologicalGroup G] [IsTopologicalGroup J]
  [PolishSpace G] [PolishSpace J] [SeparableSpace G] [SeparableSpace J]
  [MeasurableSpace G] [MeasurableSpace J] [BorelSpace G] [BorelSpace J]
  [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
  {P : BorelQuotientPresentation X} {R : BorelQuotientPresentation Y}

local notation "Geometry" =>
  (fun (_ : CHOrdinalStage) (a : CHStagePackage P R) => CHStageGeometry (G := G) (J := J) a)

/-- Apply the prescribed active successor, preserve the other topology,
and retain the resulting geometry for later ordinal limits. -/
theorem exists_CHOrdinalSuccessorFrame
    (α : CHOrdinalStage.{u}) (last : Set.Iio α) (hLast : ∀ j : Set.Iio α, j ≤ last)
    (hOrbitLeft : ∀ x y : X, P.relation.r x y ↔ y ∈ MulAction.orbit G x)
    (hOrbitRight : ∀ x y : Y, R.relation.r x y ↔ y ∈ MulAction.orbit J x)
    (past : ∀ j, j < α → CHHistoryFrame Geometry j)
    (hPast : ∀ j (hj : j < α), CHHistoryFrame.CompatibleWith
      (fun k hk => past k (hk.trans hj)) (past j hj))
    (phase : α ∈ range (pairedLeftTestStage : CHOrdinalStage.{u} ↪ CHOrdinalStage.{u}) ∨
      α ∈ range (pairedRightTestStage : CHOrdinalStage.{u} ↪ CHOrdinalStage.{u}))
    (testLeft : Option (MeasurableQuotientEvent P)) (testRight : Option (MeasurableQuotientEvent R))
    (offLeft : α ∉ range (pairedLeftTestStage : CHOrdinalStage.{u} ↪ CHOrdinalStage.{u}) → testLeft = none)
    (offRight : α ∉ range (pairedRightTestStage : CHOrdinalStage.{u} ↪ CHOrdinalStage.{u}) → testRight = none) :
    let hSmulLeft := fun (g : G) (x : X) =>
      (hOrbitLeft _ _).mpr (MulAction.mem_orbit_iff.mpr ⟨g, rfl⟩)
    let hSmulRight := fun (g : J) (y : Y) =>
      (hOrbitRight _ _).mpr (MulAction.mem_orbit_iff.mpr ⟨g, rfl⟩)
    (∀ j (hj : j < α), CHOrdinalGeometryInvariant hSmulLeft hSmulRight j
      (fun k hk => past k (hk.trans hj)) (past j hj)) →
    ∃ f : CHHistoryFrame Geometry α,
      CHHistoryFrame.CompatibleWith past f ∧
      CHOrdinalGeometryInvariant hSmulLeft hSmulRight α past f ∧
      f.current.FixesTests testLeft testRight := by
  dsimp only
  intro hGeometry
  letI : Countable (Set.Iio α) := countable_ordinalInitialSegment α
  let previous (j : Set.Iio α) := past j.val j.property
  have hBefore (j : Set.Iio α) :
      (previous last).payload.left.Refines (previous j).payload.left ∧
      (previous last).payload.right.Refines (previous j).payload.right := by
    rcases eq_or_lt_of_le (hLast j) with hEq | hlt
    · subst j
      exact ⟨(previous last).payload.left.refines_refl, (previous last).payload.right.refines_refl⟩
    · exact ⟨(hGeometry last.val last.property).left_refines j.val hlt,
        (hGeometry last.val last.property).right_refines j.val hlt⟩
  rcases phase with hPhase | hPhase
  · have hNoRight : α ∉ range (pairedRightTestStage : CHOrdinalStage.{u} ↪ CHOrdinalStage.{u}) := by
      exact Set.disjoint_left.mp pairedTestStage_ranges_disjoint hPhase
    let chosen := testLeft.getD (⟨∅, MeasurableSet.empty⟩ : MeasurableQuotientEvent P)
    obtain ⟨next, geo, incoming, hCompatible, hRefines, hIdle, hActive, hFixed, hEarlier⟩ :=
      exists_CHLeftGeometricSuccessorFrame past hPast last hLast hOrbitLeft chosen
    letI : MeasurableSpace next.labels := next.measurableLabels
    letI : StandardBorelSpace next.labels := next.standardLabels
    refine ⟨CHHistoryFrame.insertStage past next geo incoming, hCompatible, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact fun j hj => hRefines.trans (hBefore ⟨j, hj⟩).1
      · intro j hj
        change geo.right.Refines (past j hj).payload.right
        rw [hIdle]
        exact (hBefore ⟨j, hj⟩).2
      · intro _ last' hLast'
        have eq : last' = last := le_antisymm (hLast last') (hLast' last)
        subst last'
        exact hActive
      · exact fun _ j hj => (hEarlier ⟨j, hj⟩).1
      · exact fun h => (hNoRight h).elim
      · exact fun h => (hNoRight h).elim
    · constructor
      · intro A hA
        have hChosen : chosen = A := by simp only [chosen, hA, Option.getD_some]
        change @CHQuotientSide.sectionEvent X next.labels _ _ next.measurableLabels
            next.standardLabels P next.stage.left (Subtype.val ⁻¹' A.val) = A.val
        rw [hChosen] at hFixed
        exact hFixed
      · intro B hB
        rw [offRight hNoRight] at hB
        cases hB
  · have hNoLeft : α ∉ range (pairedLeftTestStage : CHOrdinalStage.{u} ↪ CHOrdinalStage.{u}) := by
      exact fun h => Set.disjoint_left.mp pairedTestStage_ranges_disjoint h hPhase
    let chosen := testRight.getD (⟨∅, MeasurableSet.empty⟩ : MeasurableQuotientEvent R)
    obtain ⟨next, geo, incoming, hCompatible, hRefines, hIdle, hActive, hFixed, hEarlier⟩ :=
      exists_CHRightGeometricSuccessorFrame past hPast last hLast hOrbitRight chosen
    letI : MeasurableSpace next.labels := next.measurableLabels
    letI : StandardBorelSpace next.labels := next.standardLabels
    refine ⟨CHHistoryFrame.insertStage past next geo incoming, hCompatible, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro j hj
        change geo.left.Refines (past j hj).payload.left
        rw [hIdle]
        exact (hBefore ⟨j, hj⟩).1
      · exact fun j hj => hRefines.trans (hBefore ⟨j, hj⟩).2
      · exact fun h => (hNoLeft h).elim
      · exact fun h => (hNoLeft h).elim
      · intro _ last' hLast'
        have eq : last' = last := le_antisymm (hLast last') (hLast' last)
        subst last'
        exact hActive
      · exact fun _ j hj => (hEarlier ⟨j, hj⟩).1
    · constructor
      · intro A hA
        rw [offLeft hNoLeft] at hA
        cases hA
      · intro B hB
        have hChosen : chosen = B := by simp only [chosen, hB, Option.getD_some]
        change @CHQuotientSide.sectionEvent Y next.labels _ _ next.measurableLabels
            next.standardLabels R next.stage.right (Subtype.val ⁻¹' B.val) = B.val
        rw [hChosen] at hFixed
        exact hFixed

end Papers.DixmierSpectra260926319v2.Certificate
