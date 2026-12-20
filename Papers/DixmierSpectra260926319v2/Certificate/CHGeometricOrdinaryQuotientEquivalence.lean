module

public import Papers.DixmierSpectra260926319v2.Certificate.CHOrdinalInitialSegments
public import Papers.DixmierSpectra260926319v2.Certificate.CHGeometricOrdinalSuccessorFrame
public import Papers.DixmierSpectra260926319v2.Certificate.CHInitialGeometry

/-!
# Measurable isomorphism of the two orbit quotients under CH

Run the geometric recursion on the actual stages below the first
uncountable ordinal. The two exhaustive schedules only prescribe tests
in their respective successor phases.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set TopologicalSpace

universe u

private theorem noPairedPhase_of_noSuccessor (α : CHOrdinalStage.{u})
    (h : ∀ β : Ordinal.{u}, Order.succ β ≠ α.val) :
    α ∉ range (pairedLeftTestStage : CHOrdinalStage.{u} ↪ CHOrdinalStage.{u}) ∧
    α ∉ range (pairedRightTestStage : CHOrdinalStage.{u} ↪ CHOrdinalStage.{u}) := by
  constructor
  · rintro ⟨β, hβ⟩
    exact h _ ((pairedLeftStageIndex_eq_succ β.val).symm.trans (congrArg Subtype.val hβ))
  · rintro ⟨β, hβ⟩
    exact h _ ((pairedRightStageIndex_eq_succ β.val).symm.trans (congrArg Subtype.val hβ))

private theorem pairedPhase_of_successor (α : CHOrdinalStage.{u})
    (h : ∃ β : Ordinal.{u}, Order.succ β = α.val) :
    α ∈ range (pairedLeftTestStage : CHOrdinalStage.{u} ↪ CHOrdinalStage.{u}) ∨
    α ∈ range (pairedRightTestStage : CHOrdinalStage.{u} ↪ CHOrdinalStage.{u}) := by
  obtain ⟨β, hPhase⟩ := exists_pairedStageIndex_of_successor h
  rcases hPhase with hLeft | hRight
  · have hβ : β < α.val := hLeft.symm ▸ ordinal_lt_pairedLeftStageIndex β
    exact Or.inl ⟨⟨β, hβ.trans α.property⟩, Subtype.ext hLeft.symm⟩
  · have hβ : β < α.val :=
      hRight.symm ▸ (ordinal_lt_pairedLeftStageIndex β).trans (pairedLeftStageIndex_lt_right β)
    exact Or.inr ⟨⟨β, hβ.trans α.property⟩, Subtype.ext hRight.symm⟩

/-- The pairwise conclusion of the quotient-Borel isomorphism theorem under
CH for continuous Polish actions with nonsmooth orbit relations and
countable closed orbit covers (TeX 3919 and 4294–4317). -/
theorem nonempty_measurableQuotientEquiv_of_CH
    {G J X Y : Type u}
    [Group G] [Group J] [MulAction G X] [MulAction J Y]
    [TopologicalSpace G] [TopologicalSpace J] [IsTopologicalGroup G] [IsTopologicalGroup J]
    [PolishSpace G] [PolishSpace J] [SeparableSpace G] [SeparableSpace J]
    [MeasurableSpace G] [MeasurableSpace J] [BorelSpace G] [BorelSpace J]
    [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    (P : BorelQuotientPresentation X) (R : BorelQuotientPresentation Y)
    (left : CHRetainedActionTopology G X) (right : CHRetainedActionTopology J Y)
    (hP : ¬ QuotientHasBorelClassifier P) (hR : ¬ QuotientHasBorelClassifier R)
    (hOrbitLeft : ∀ x y : X, P.relation.r x y ↔ y ∈ MulAction.orbit G x)
    (hOrbitRight : ∀ x y : Y, R.relation.r x y ↔ y ∈ MulAction.orbit J x)
    (hCH : (Cardinal.continuum : Cardinal.{u}) = Cardinal.aleph 1) :
    Nonempty (Quotient P.relation ≃ᵐ Quotient R.relation) := by
  classical
  let Geometry (_ : CHOrdinalStage.{u}) (a : CHStagePackage P R) := CHStageGeometry (G := G) (J := J) a
  let hSmulLeft : ∀ (g : G) (x : X), P.relation.r x (g • x) :=
    fun g x => (hOrbitLeft x (g • x)).mpr (MulAction.mem_orbit x g)
  let hSmulRight : ∀ (g : J) (y : Y), R.relation.r y (g • y) :=
    fun g y => (hOrbitRight y (g • y)).mpr (MulAction.mem_orbit y g)
  obtain ⟨initial, initialGeo, _, _, _⟩ :=
    exists_CHInitialGeometry P R left right hP hR hOrbitLeft hOrbitRight
  letI : ∀ i : CHOrdinalStage.{u}, Nonempty (CHHistoryFrame Geometry i) := fun _ =>
    ⟨⟨initial, initialGeo, fun _ _ => initial,
      fun _ _ => CHStagePackage.Transition.refl initial⟩⟩
  obtain ⟨testLeft, testRight, hLeft, hRight, offLeft, offRight, _⟩ :=
    exists_CHPairedQuotientTests P R hCH
  have hFix (α : CHOrdinalStage.{u}) (a : CHStagePackage P R)
      (hL : α ∉ range (pairedLeftTestStage : CHOrdinalStage.{u} ↪ CHOrdinalStage.{u}))
      (hR : α ∉ range (pairedRightTestStage : CHOrdinalStage.{u} ↪ CHOrdinalStage.{u})) :
      a.FixesTests (testLeft α) (testRight α) := by
    constructor
    · intro A hA
      rw [offLeft α hL] at hA
      cases hA
    · intro B hB
      rw [offRight α hR] at hB
      cases hB
  apply nonempty_measurableQuotientEquiv_of_localScheduledExtensions Geometry testLeft testRight
    (fun A => by
      obtain ⟨i, hi⟩ := hLeft A
      exact ⟨pairedLeftTestStage i, hi⟩)
    (fun B => by
      obtain ⟨i, hi⟩ := hRight B
      exact ⟨pairedRightTestStage i, hi⟩)
    (CHOrdinalGeometryInvariant hSmulLeft hSmulRight)
  intro α past hPast
  have hCompatible j hj := (hPast j hj).1
  have hInvariant j hj := (hPast j hj).2.1
  by_cases hZero : α.val = 0
  · let hEmpty := isEmpty_ordinalInitialSegment_of_eq_zero α hZero
    have noOld (j : CHOrdinalStage.{u}) (hj : j < α) : False := hEmpty.false ⟨j, hj⟩
    have hNoSucc (β : Ordinal.{u}) : Order.succ β ≠ α.val := by
      intro hβ
      have hBad : β < (0 : Ordinal.{u}) := (hβ.trans hZero) ▸ Order.lt_succ β
      exact (not_lt_of_ge (bot_le : (0 : Ordinal.{u}) ≤ β)) hBad
    obtain ⟨hNoLeft, hNoRight⟩ := noPairedPhase_of_noSuccessor α hNoSucc
    let incoming (j : Set.Iio α) :
        (past j.val j.property).current.Transition initial :=
      (hEmpty.false j).elim
    let f := CHHistoryFrame.insertStage past initial initialGeo incoming
    refine ⟨f, ?_, ?_, hFix α initial hNoLeft hNoRight⟩
    · exact ⟨fun _ _ => rfl, fun _ k _ hk _ => (noOld k hk).elim⟩
    · exact ⟨fun j hj => (noOld j hj).elim, fun j hj => (noOld j hj).elim,
        fun h => (hNoLeft h).elim, fun h => (hNoLeft h).elim,
        fun h => (hNoRight h).elim, fun h => (hNoRight h).elim⟩
  by_cases hLimit : Order.IsSuccLimit α.val
  · obtain ⟨f, hf, hGeo, _, _⟩ :=
      exists_CHOrdinalLimitFrame α hLimit hOrbitLeft hOrbitRight past hCompatible hInvariant
    obtain ⟨hNoLeft, hNoRight⟩ := noPairedPhase_of_noSuccessor α hLimit.succ_ne
    exact ⟨f, hf, hGeo, hFix α f.current hNoLeft hNoRight⟩
  have hNotPrelimit : ¬ Order.IsSuccPrelimit α.val := by
    rcases Order.not_isSuccLimit_iff.mp hLimit with hMin | hPre
    · exact (hZero (isMin_iff_eq_bot.mp hMin)).elim
    · exact hPre
  obtain ⟨β, hβ⟩ := Order.not_isSuccPrelimit_iff_mem_range_succ.mp hNotPrelimit
  obtain ⟨last, _, hLast⟩ := ordinalInitialSegment_hasGreatest_of_succ α hβ.symm
  exact exists_CHOrdinalSuccessorFrame α last hLast hOrbitLeft hOrbitRight past hCompatible
    (pairedPhase_of_successor α ⟨β, hβ⟩) (testLeft α) (testRight α) (offLeft α) (offRight α)
    hInvariant

end Papers.DixmierSpectra260926319v2.Certificate
