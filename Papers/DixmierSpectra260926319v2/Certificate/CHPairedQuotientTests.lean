module

public import Papers.DixmierSpectra260926319v2.Certificate.CHOrdinalInitialSegments
public import Papers.DixmierSpectra260926319v2.Certificate.CHQuotientEventScheduling
public import Papers.DixmierSpectra260926319v2.Certificate.CHPairedOrdinalSchedule

/-!
# Assigning the two exhaustive event schedules to disjoint phases

Each ordinal in the range of one phase receives the event from the
corresponding schedule. The tests are exhaustive on their respective
phases, and no index carries both kinds of test.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set

universe u

private noncomputable def testOnPhase {I A : Type*} (phase : I ↪ I)
    (schedule : I → A) (i : I) : Option A := by
  classical
  exact if h : i ∈ range phase then some (schedule (Classical.choose h)) else none

private theorem testOnPhase_apply {I A : Type*} (phase : I ↪ I)
    (schedule : I → A) (i : I) : testOnPhase phase schedule (phase i) = some (schedule i) := by
  classical
  let hi : phase i ∈ range phase := mem_range_self i
  unfold testOnPhase
  rw [dif_pos hi]
  exact congrArg (fun j => some (schedule j)) (phase.injective (Classical.choose_spec hi))

private theorem testOnPhase_off {I A : Type*} (phase : I ↪ I) (schedule : I → A)
    {i : I} (hi : i ∉ range phase) : testOnPhase phase schedule i = none := by
  classical
  simp only [testOnPhase, dif_neg hi]

/-- Put the CH schedules on the two chosen disjoint families of stage
indices. Every event has a test at an index of the specified phase. -/
theorem exists_CHQuotientTests_on_pairedEmbeddings
    {X Y : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y]
    (P : BorelQuotientPresentation X) (R : BorelQuotientPresentation Y)
    (hCH : (Cardinal.continuum : Cardinal.{u}) = Cardinal.aleph 1)
    (left right : CHOrdinalStage.{u} ↪ CHOrdinalStage.{u}) (hDisjoint : Disjoint (range left) (range right)) :
    ∃ testLeft : CHOrdinalStage.{u} → Option (MeasurableQuotientEvent P),
      ∃ testRight : CHOrdinalStage.{u} → Option (MeasurableQuotientEvent R),
        (∀ A : MeasurableQuotientEvent P, ∃ i : CHOrdinalStage.{u}, testLeft (left i) = some A) ∧
        (∀ B : MeasurableQuotientEvent R, ∃ i : CHOrdinalStage.{u}, testRight (right i) = some B) ∧
        (∀ i : CHOrdinalStage.{u}, i ∉ range left → testLeft i = none) ∧
        (∀ i : CHOrdinalStage.{u}, i ∉ range right → testRight i = none) ∧
        ∀ i : CHOrdinalStage.{u}, testLeft i = none ∨ testRight i = none := by
  classical
  obtain ⟨scheduleLeft, hLeft⟩ := exists_measurableQuotientEvent_schedule_Iio P hCH
  obtain ⟨scheduleRight, hRight⟩ := exists_measurableQuotientEvent_schedule_Iio R hCH
  refine ⟨testOnPhase left scheduleLeft, testOnPhase right scheduleRight, ?_, ?_,
    fun _ hi => testOnPhase_off left scheduleLeft hi,
    fun _ hi => testOnPhase_off right scheduleRight hi, ?_⟩
  · intro A
    obtain ⟨i, hi⟩ := hLeft A
    exact ⟨i, (testOnPhase_apply left scheduleLeft i).trans (congrArg some hi)⟩
  · intro B
    obtain ⟨i, hi⟩ := hRight B
    exact ⟨i, (testOnPhase_apply right scheduleRight i).trans (congrArg some hi)⟩
  · intro i
    by_cases hi : i ∈ range left
    · exact Or.inr (testOnPhase_off right scheduleRight (Set.disjoint_left.mp hDisjoint hi))
    · exact Or.inl (testOnPhase_off left scheduleLeft hi)

/-- The left phase of the actual ordinal schedule below the first
uncountable ordinal. -/
def pairedLeftTestStage : CHOrdinalStage.{u} ↪ CHOrdinalStage.{u} where
  toFun β := ⟨pairedLeftStageIndex β.val,
    (pairedStageIndices_lt_of_isSuccLimit (Cardinal.isSuccLimit_omega (1 : Ordinal.{u})) β.property).1⟩
  inj' := fun _ _ h => Subtype.ext (pairedLeftStageIndex_strictMono.injective (congrArg Subtype.val h))

/-- The right phase of the actual ordinal schedule below the first
uncountable ordinal. -/
def pairedRightTestStage : CHOrdinalStage.{u} ↪ CHOrdinalStage.{u} where
  toFun β := ⟨pairedRightStageIndex β.val,
    (pairedStageIndices_lt_of_isSuccLimit (Cardinal.isSuccLimit_omega (1 : Ordinal.{u})) β.property).2⟩
  inj' := fun _ _ h => Subtype.ext (pairedRightStageIndex_strictMono.injective (congrArg Subtype.val h))

theorem pairedTestStage_ranges_disjoint :
    Disjoint (range (pairedLeftTestStage : CHOrdinalStage.{u} ↪ CHOrdinalStage.{u})) (range (pairedRightTestStage : CHOrdinalStage.{u} ↪ CHOrdinalStage.{u})) := by
  apply Set.disjoint_left.mpr
  rintro i ⟨a, ha⟩ ⟨b, hb⟩
  exact Set.disjoint_left.mp pairedStageIndex_ranges_disjoint
    ⟨a.val, congrArg Subtype.val ha⟩ ⟨b.val, congrArg Subtype.val hb⟩

/-- The actual ordinal phases give exhaustive left and right schedules
of measurable quotient events under CH. -/
theorem exists_CHPairedQuotientTests
    {X Y : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y]
    (P : BorelQuotientPresentation X) (R : BorelQuotientPresentation Y)
    (hCH : (Cardinal.continuum : Cardinal.{u}) = Cardinal.aleph 1) :
    ∃ testLeft : CHOrdinalStage.{u} → Option (MeasurableQuotientEvent P),
      ∃ testRight : CHOrdinalStage.{u} → Option (MeasurableQuotientEvent R),
        (∀ A : MeasurableQuotientEvent P, ∃ i : CHOrdinalStage.{u}, testLeft (pairedLeftTestStage i) = some A) ∧
        (∀ B : MeasurableQuotientEvent R, ∃ i : CHOrdinalStage.{u}, testRight (pairedRightTestStage i) = some B) ∧
        (∀ i : CHOrdinalStage.{u}, i ∉ range (pairedLeftTestStage : CHOrdinalStage.{u} ↪ CHOrdinalStage.{u}) → testLeft i = none) ∧
        (∀ i : CHOrdinalStage.{u}, i ∉ range (pairedRightTestStage : CHOrdinalStage.{u} ↪ CHOrdinalStage.{u}) → testRight i = none) ∧
        ∀ i : CHOrdinalStage.{u}, testLeft i = none ∨ testRight i = none :=
  exists_CHQuotientTests_on_pairedEmbeddings P R hCH pairedLeftTestStage pairedRightTestStage
    pairedTestStage_ranges_disjoint

end Papers.DixmierSpectra260926319v2.Certificate
