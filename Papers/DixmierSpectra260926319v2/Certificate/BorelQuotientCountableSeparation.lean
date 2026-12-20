module

public import Papers.DixmierSpectra260926319v2.Certificate.OrbitRetractionCore
public import Papers.DixmierSpectra260926319v2.Certificate.BorelQuotientRestriction
public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated

/-!
# Countable separation of the ordinary quotient

This relates Glimm's condition on the Mackey quotient sigma-algebra
to the representative-space classifier used in the CH theorem.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set

variable {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
  [MeasurableSpace Y] [StandardBorelSpace Y]

/-- A representative-space classifier descends to an injective measurable
map on the ordinary quotient, and every such map gives a classifier. -/
theorem quotientHasBorelClassifier_iff_measurableInjection
    (P : BorelQuotientPresentation X) :
    QuotientHasBorelClassifier P ↔
      ∃ f : Quotient P.relation → ℕ → Bool, Measurable f ∧ Function.Injective f := by
  constructor
  · rintro ⟨c, hc, hClass⟩
    let f : Quotient P.relation → ℕ → Bool :=
      Quotient.lift c fun a b h => (hClass a b).mp h
    refine ⟨f, measurable_from_quotient.mpr hc, ?_⟩
    intro q r
    refine Quotient.inductionOn₂ q r fun x y h => ?_
    exact Quotient.sound ((hClass x y).mpr h)
  · rintro ⟨f, hf, hInj⟩
    refine ⟨f ∘ P.quotientMap, hf.comp P.measurable_quotientMap, fun x y => ?_⟩
    exact P.quotientMap_eq_iff.symm.trans hInj.eq_iff.symm

/-- Smoothness is equivalent to countable separation of the ordinary
quotient sigma-algebra, on the exact setoid of the presentation. -/
theorem quotientHasBorelClassifier_iff_countablySeparated
    (P : BorelQuotientPresentation X) :
    QuotientHasBorelClassifier P ↔ MeasurableSpace.CountablySeparated (Quotient P.relation) := by
  rw [quotientHasBorelClassifier_iff_measurableInjection]
  constructor
  · rintro ⟨f, hf, hInj⟩
    let tests (n : ℕ) : Set (Quotient P.relation) := {q | f q n = true}
    apply MeasurableSpace.countablySeparated_def.mpr
    refine ⟨⟨range tests, countable_range _, ?_, ?_⟩⟩
    · rintro _ ⟨n, rfl⟩
      exact ((measurable_pi_apply n).comp hf) (measurableSet_singleton true)
    · intro q _ r _ h
      apply hInj
      funext n
      exact Bool.eq_iff_iff.mpr (h (tests n) (mem_range_self n))
  · intro h
    letI := h
    exact MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated (Quotient P.relation)

/-- A measurable isomorphism of the quotient sigma-algebras transports
smoothness. This also applies to the quotient map of a classwise
Borel equivalence, including the GNS comparison. -/
theorem quotientHasBorelClassifier_iff_of_quotientEquiv
    {P : BorelQuotientPresentation X} {R : BorelQuotientPresentation Y}
    (e : Quotient P.relation ≃ᵐ Quotient R.relation) :
    QuotientHasBorelClassifier P ↔ QuotientHasBorelClassifier R := by
  rw [quotientHasBorelClassifier_iff_measurableInjection,
    quotientHasBorelClassifier_iff_measurableInjection]
  constructor
  · rintro ⟨f, hf, hInj⟩
    exact ⟨f ∘ e.symm, hf.comp e.symm.measurable, hInj.comp e.symm.injective⟩
  · rintro ⟨f, hf, hInj⟩
    exact ⟨f ∘ e, hf.comp e.measurable, hInj.comp e.injective⟩

end Papers.DixmierSpectra260926319v2.Certificate
