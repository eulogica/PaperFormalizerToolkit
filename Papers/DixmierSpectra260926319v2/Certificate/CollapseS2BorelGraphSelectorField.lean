module
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseS2BorelGraphSelector

/-!
PF-038: compose the Borel graph selector from §2.2, Lemma 2.6 with a measurable parameter field.
Given a Borel graph with unique fibers and a measurable parameter map whose values lie in the
projection range, this module produces a measurable selected field and proves that every selected
value lies over its parameter in the graph. The representation/intertwiner graph and its Borelness
remain to be constructed for the paper's `Irr(D)` space.
-/

@[expose] public section

noncomputable section

namespace Papers.DixmierSpectra260926319v2.Certificate.CollapseS2BorelGraphSelectorField

open Papers.DixmierSpectra260926319v2.Certificate.CollapseS2BorelGraphSelector

universe u v w

variable {P : Type u} {Y : Type v} {Z : Type w}
  [MeasurableSpace P] [StandardBorelSpace P]
  [MeasurableSpace Y] [StandardBorelSpace Y]
  [MeasurableSpace Z]

/-- The selector from a Borel graph, evaluated along a measurable parameter field landing in the
range of its graph projection. -/
def normalizedGraphSelectorField (N : Set (P × Y))
    (hN : MeasurableSet N)
    (hUnique : ∀ p y₁ y₂, (p, y₁) ∈ N → (p, y₂) ∈ N → y₁ = y₂)
    (parameter : Z → P)
    (hInRange : ∀ z, parameter z ∈ Set.range (normalizedGraphProjection N)) : Z → Y :=
  fun z => normalizedGraphSelector N hN hUnique ⟨parameter z, hInRange z⟩

/-- The graph-selected field is measurable as soon as its parameter field is measurable. -/
theorem measurable_normalizedGraphSelectorField (N : Set (P × Y))
    (hN : MeasurableSet N)
    (hUnique : ∀ p y₁ y₂, (p, y₁) ∈ N → (p, y₂) ∈ N → y₁ = y₂)
    (parameter : Z → P) (hParameter : Measurable parameter)
    (hInRange : ∀ z, parameter z ∈ Set.range (normalizedGraphProjection N)) :
    Measurable (normalizedGraphSelectorField N hN hUnique parameter hInRange) := by
  have hRange : Measurable (fun z : Z =>
      (⟨parameter z, hInRange z⟩ : Set.range (normalizedGraphProjection N))) :=
    Measurable.subtype_mk hParameter (h := hInRange)
  exact (measurable_normalizedGraphSelector N hN hUnique).comp hRange

/-- Every value of the selected field belongs to the graph over the corresponding parameter. -/
theorem normalizedGraphSelectorField_spec (N : Set (P × Y))
    (hN : MeasurableSet N)
    (hUnique : ∀ p y₁ y₂, (p, y₁) ∈ N → (p, y₂) ∈ N → y₁ = y₂)
    (parameter : Z → P)
    (hInRange : ∀ z, parameter z ∈ Set.range (normalizedGraphProjection N)) (z : Z) :
    (parameter z, normalizedGraphSelectorField N hN hUnique parameter hInRange z) ∈ N :=
  normalizedGraphSelector_spec N hN hUnique ⟨parameter z, hInRange z⟩

end Papers.DixmierSpectra260926319v2.Certificate.CollapseS2BorelGraphSelectorField

end
