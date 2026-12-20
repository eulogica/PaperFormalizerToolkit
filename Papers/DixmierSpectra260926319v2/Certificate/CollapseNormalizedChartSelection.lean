module

public import Papers.DixmierSpectra260926319v2.Certificate.CollapseS2BorelGraphSelector

/-!
# Countable gluing for normalized Borel graphs

Choose the first normalized graph with a point over the parameter. The
range of each graph is Borel by the named Lusin–Souslin input. The
selected graph point is measurable because each graph has unique fibers.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set
open CollapseS2BorelGraphSelector

/-- A countable Borel family of single-valued graphs covering the
parameter space admits a measurable selector in their union. -/
theorem exists_measurable_selector_of_normalized_graph_cover
    {P Y : Type*} [MeasurableSpace P] [StandardBorelSpace P]
    [MeasurableSpace Y] [StandardBorelSpace Y]
    (y₀ : Y) (N : ℕ → Set (P × Y)) (hN : ∀ n, MeasurableSet (N n))
    (hUnique : ∀ n p y z, (p, y) ∈ N n → (p, z) ∈ N n → y = z)
    (hCover : ∀ p, ∃ n y, (p, y) ∈ N n) :
    ∃ f : P → Y, Measurable f ∧ ∀ p, ∃ n, (p, f p) ∈ N n := by
  classical
  let A (n : ℕ) := Set.range (normalizedGraphProjection (N n))
  have hA (n : ℕ) : MeasurableSet (A n) := by
    letI : StandardBorelSpace (NormalizedGraph (N n)) := (hN n).standardBorel
    exact (kechris1995_corollary_15_2_lusin_souslin _
      (measurable_normalizedGraphProjection (N n))
      (injective_normalizedGraphProjection (N n) (hUnique n))).measurableSet_range
  have hAvailable (p : P) : ∃ n, p ∈ A n := by
    obtain ⟨n, y, hy⟩ := hCover p
    exact ⟨n, ⟨⟨(p, y), hy⟩, rfl⟩⟩
  let f (n : ℕ) (p : P) : Y :=
    if hp : p ∈ A n then normalizedGraphSelector (N n) (hN n) (hUnique n) ⟨p, hp⟩ else y₀
  have hf (n : ℕ) : Measurable (f n) :=
    Measurable.dite (measurable_normalizedGraphSelector (N n) (hN n) (hUnique n))
      measurable_const (hA n)
  let choose (p : P) := Nat.find (hAvailable p)
  have hChosen (p : P) : p ∈ A (choose p) := Nat.find_spec (hAvailable p)
  refine ⟨fun p => f (choose p) p, Measurable.find hf hA hAvailable, ?_⟩
  intro p
  refine ⟨choose p, ?_⟩
  simpa only [f, dif_pos (hChosen p)] using
    normalizedGraphSelector_spec (N (choose p)) (hN (choose p)) (hUnique (choose p))
      ⟨p, hChosen p⟩

end Papers.DixmierSpectra260926319v2.Certificate
