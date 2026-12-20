module

public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.PositiveRestrictions

open MeasureTheory

variable {X β : Type*} [MeasurableSpace X] {μ : Measure X} [NullSingletonClass μ]

/-- A reduction on a positive-measure set cannot be essentially constant when all source
equivalence classes are countable and the measure has zero point masses. -/
theorem no_reduction_if_essentially_constant
    (R : X → X → Prop) (Q : β → β → Prop)
    (countableClasses : ∀ x, {y | R y x}.Countable)
    (S : Set X) (f : X → β)
    (hreduce : ∀ {x y}, x ∈ S → y ∈ S → (Q (f x) (f y) ↔ R x y))
    (hS : 0 < μ S)
    (hconstant : ∃ x₀ ∈ S,
      μ {x | x ∈ S ∧ Q (f x) (f x₀)} = μ S) :
    False := by
  obtain ⟨x₀, hx₀S, hconstant⟩ := hconstant
  let E : Set X := {x | x ∈ S ∧ Q (f x) (f x₀)}
  have hE_subset : E ⊆ {x | R x x₀} := by
    rintro x ⟨hxS, hfx⟩
    exact (hreduce hxS hx₀S).mp hfx
  have hE_countable : E.Countable := (countableClasses x₀).mono hE_subset
  have hE_zero : μ E = 0 := hE_countable.measure_zero μ
  have hE_eq : μ E = μ S := by simpa [E] using hconstant
  rw [hE_eq] at hE_zero
  exact (ne_of_gt hS) hE_zero

end Papers.DixmierSpectra260926319v2.Certificate.PositiveRestrictions

end
