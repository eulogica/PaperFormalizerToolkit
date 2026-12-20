module

public import Papers.DixmierSpectra260926319v2.Certificate.BorelQuotientRestriction
public import Mathlib.MeasureTheory.MeasurableSpace.Card
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Scheduling measurable quotient events under CH

The quotient events are actual measurable subsets of the quotient.
Representative preimages bound their number by the continuum. Under CH
they can therefore all be scheduled along the first uncountable ordinal.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Cardinal Set

universe u

variable {X : Type u} [mX : MeasurableSpace X] [StandardBorelSpace X]

/-- A measurable event in the quotient sigma-algebra. -/
abbrev MeasurableQuotientEvent (P : BorelQuotientPresentation X) :=
  {A : Set (Quotient P.relation) // MeasurableSet A}

/-- The surjective representative map embeds the quotient events into
the measurable subsets of the representative space by preimage. -/
def measurableQuotientEventPreimage (P : BorelQuotientPresentation X) :
    MeasurableQuotientEvent P ↪ {A : Set X // MeasurableSet A} where
  toFun A := ⟨P.quotientMap ⁻¹' A.val, P.measurableSet_quotient_iff.mp A.property⟩
  inj' := by
    intro A B h
    apply Subtype.ext
    exact (Set.preimage_injective.mpr P.quotientMap_surjective) (congrArg Subtype.val h)

/-- The quotient sigma-algebra of a standard Borel presentation has
cardinality at most the continuum. -/
theorem cardinal_measurableQuotientEvent_le_continuum (P : BorelQuotientPresentation X) :
    #(MeasurableQuotientEvent P) ≤ (Cardinal.continuum : Cardinal.{u}) := by
  refine (measurableQuotientEventPreimage P).cardinal_le.trans ?_
  letI hCountablyGenerated : MeasurableSpace.CountablyGenerated X := inferInstance
  obtain ⟨g, hg, hm⟩ := hCountablyGenerated.isCountablyGenerated
  have hGen : #g ≤ (Cardinal.continuum : Cardinal.{u}) :=
    (Cardinal.mk_le_aleph0_iff.mpr hg).trans Cardinal.aleph0_le_continuum
  change #{A : Set X | @MeasurableSet X mX A} ≤ (Cardinal.continuum : Cardinal.{u})
  rw [hm]
  exact MeasurableSpace.cardinal_measurableSet_le_continuum hGen

/-- Under CH, a schedule of length `ω₁` reaches every measurable quotient
event. The empty event supplies a value at any unused index. -/
theorem exists_measurableQuotientEvent_schedule (P : BorelQuotientPresentation X)
    (hCH : (Cardinal.continuum : Cardinal.{u}) = Cardinal.aleph 1) :
    ∃ schedule : (Ordinal.omega (1 : Ordinal.{u})).ToType → MeasurableQuotientEvent P,
      Function.Surjective schedule := by
  have hCard :
      #(MeasurableQuotientEvent P) ≤ #((Ordinal.omega (1 : Ordinal.{u})).ToType) := by
    rw [Cardinal.mk_toType, Ordinal.card_omega, ← hCH]
    exact cardinal_measurableQuotientEvent_le_continuum P
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hCard
  letI : Nonempty (MeasurableQuotientEvent P) := ⟨⟨∅, MeasurableSet.empty⟩⟩
  exact ⟨Function.invFun e, Function.invFun_surjective e.injective⟩

/-- The same schedule indexed by the actual ordinals below `ω₁`. -/
theorem exists_measurableQuotientEvent_schedule_Iio (P : BorelQuotientPresentation X)
    (hCH : (Cardinal.continuum : Cardinal.{u}) = Cardinal.aleph 1) :
    ∃ schedule : Set.Iio (Ordinal.omega (1 : Ordinal.{u})) → MeasurableQuotientEvent P,
      Function.Surjective schedule := by
  obtain ⟨schedule, hSchedule⟩ := exists_measurableQuotientEvent_schedule P hCH
  let o := Ordinal.omega (1 : Ordinal.{u})
  let e : Set.Iio o ≃o o.ToType := Ordinal.ToType.mk
  exact ⟨schedule ∘ e, hSchedule.comp e.surjective⟩

end Papers.DixmierSpectra260926319v2.Certificate
