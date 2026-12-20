module
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Embedding

/-!
PF-032: a generic normalized Borel-graph selector bridge for the selector step in
arXiv:2609.26319v2, §2.2, Lemma 2.6.

The graph, its Borelness, and uniqueness of its vertical fibers are explicit inputs. The module
does not construct the fixed-dimension representation space, prove that the intertwining graph is
Borel, or derive uniqueness from Schur's lemma. It uses the separately named Kechris
Lusin–Souslin gate below for the measurable embedding of an injective Borel map between standard
Borel spaces. Mathlib contains a proof of an equivalent theorem, but this paper-local bridge calls
the cited gate so the literature dependency is explicit.
-/

@[expose] public section

noncomputable section

namespace Papers.DixmierSpectra260926319v2.Certificate.CollapseS2BorelGraphSelector

universe u v

/-- Lusin–Souslin in the measurable-embedding form needed here: a measurable injection between
standard Borel spaces is a measurable embedding. This is the Borel-image and Borel-inverse result
used for the normalized graph projection in arXiv:2609.26319v2, §2.2, Lemma 2.6, citing
Alexander S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics 156,
Springer-Verlag, New York, 1995, Corollary 15.2. -/
axiom kechris1995_corollary_15_2_lusin_souslin
    {X : Type u} {Y : Type v} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y] (f : X → Y)
    (hf : Measurable f) (hinj : Function.Injective f) : MeasurableEmbedding f

variable {P : Type u} {Y : Type v}
  [MeasurableSpace P] [StandardBorelSpace P]
  [MeasurableSpace Y] [StandardBorelSpace Y]

/-- The subtype of a proposed graph `N ⊆ P × Y`. -/
abbrev NormalizedGraph (N : Set (P × Y)) := {z : P × Y // z ∈ N}

/-- Projection of a graph onto its parameter coordinate. -/
def normalizedGraphProjection (N : Set (P × Y)) : NormalizedGraph N → P :=
  fun z => z.val.1

/-- The graph projection is measurable for the induced measurable structure on its subtype. -/
theorem measurable_normalizedGraphProjection (N : Set (P × Y)) :
    Measurable (normalizedGraphProjection N) := by
  exact measurable_fst.comp measurable_subtype_coe

/-- Uniqueness of vertical fibers makes the graph projection injective. -/
theorem injective_normalizedGraphProjection (N : Set (P × Y))
    (hUnique : ∀ p y₁ y₂, (p, y₁) ∈ N → (p, y₂) ∈ N → y₁ = y₂) :
    Function.Injective (normalizedGraphProjection N) := by
  intro z w h
  apply Subtype.ext
  apply Prod.ext
  · exact h
  · change z.val.1 = w.val.1 at h
    have hw : (z.val.1, w.val.2) ∈ N := by
      rw [h]
      exact w.property
    exact hUnique _ _ _ z.property hw

/-- Under a Borel graph and unique vertical fibers, the normalized graph determines a selector
on the measurable range of its projection. This is a generic bridge, conditional on those graph
hypotheses; it is not the representation/intertwiner existence statement of Lemma 2.6. -/
noncomputable def normalizedGraphSelector (N : Set (P × Y))
    (hN : MeasurableSet N)
    (hUnique : ∀ p y₁ y₂, (p, y₁) ∈ N → (p, y₂) ∈ N → y₁ = y₂) :
    Set.range (normalizedGraphProjection N) → Y := by
  letI : StandardBorelSpace (NormalizedGraph N) := hN.standardBorel
  let hEmb : MeasurableEmbedding (normalizedGraphProjection N) :=
    kechris1995_corollary_15_2_lusin_souslin _
      (measurable_normalizedGraphProjection N)
      (injective_normalizedGraphProjection N hUnique)
  exact fun p => (hEmb.equivRange.symm p).val.2

/-- The selector is measurable on the projection range. -/
theorem measurable_normalizedGraphSelector (N : Set (P × Y))
    (hN : MeasurableSet N)
    (hUnique : ∀ p y₁ y₂, (p, y₁) ∈ N → (p, y₂) ∈ N → y₁ = y₂) :
    Measurable (normalizedGraphSelector N hN hUnique) := by
  letI : StandardBorelSpace (NormalizedGraph N) := hN.standardBorel
  let hEmb : MeasurableEmbedding (normalizedGraphProjection N) :=
    kechris1995_corollary_15_2_lusin_souslin _
      (measurable_normalizedGraphProjection N)
      (injective_normalizedGraphProjection N hUnique)
  change Measurable (fun p : Set.range (normalizedGraphProjection N) =>
    (hEmb.equivRange.symm p).val.2)
  exact (measurable_snd.comp measurable_subtype_coe).comp
    hEmb.equivRange.symm.measurable

/-- The selected point lies in the prescribed graph over its parameter. -/
theorem normalizedGraphSelector_spec (N : Set (P × Y))
    (hN : MeasurableSet N)
    (hUnique : ∀ p y₁ y₂, (p, y₁) ∈ N → (p, y₂) ∈ N → y₁ = y₂)
    (p : Set.range (normalizedGraphProjection N)) :
    (p.val, normalizedGraphSelector N hN hUnique p) ∈ N := by
  letI : StandardBorelSpace (NormalizedGraph N) := hN.standardBorel
  let hEmb : MeasurableEmbedding (normalizedGraphProjection N) :=
    kechris1995_corollary_15_2_lusin_souslin _
      (measurable_normalizedGraphProjection N)
      (injective_normalizedGraphProjection N hUnique)
  let z := hEmb.equivRange.symm p
  have hz : normalizedGraphProjection N z = p.val := by
    have hp := hEmb.equivRange.apply_symm_apply p
    simp only [MeasurableEmbedding.equivRange_apply] at hp
    exact congrArg Subtype.val hp
  change (p.val, z.val.2) ∈ N
  rw [← hz]
  exact z.property

end Papers.DixmierSpectra260926319v2.Certificate.CollapseS2BorelGraphSelector

end
