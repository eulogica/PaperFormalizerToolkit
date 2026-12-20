module

public import Mathlib.Data.Set.Countable
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Borel equality of the ranges of sequences

Inclusion of one range in the other is a countable intersection of countable
unions of tests of equality between two coordinates. Equality of ranges is
inclusion in both directions.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

private theorem sequence_range_subset_iff {A : Type*} (x y : ℕ → A) :
    Set.range x ⊆ Set.range y ↔ ∀ n : ℕ, ∃ m : ℕ, x n = y m := by
  constructor
  · intro h n
    obtain ⟨m, hm⟩ := h (show x n ∈ Set.range x from ⟨n, rfl⟩)
    exact ⟨m, hm.symm⟩
  · intro h a ha
    obtain ⟨n, rfl⟩ := ha
    obtain ⟨m, hm⟩ := h n
    exact ⟨m, hm.symm⟩

/-- Directional range inclusion is measurable under the product and sequence sigma algebras. -/
theorem measurableSet_countableRangeSubset {A : Type*} [MeasurableSpace A] [MeasurableEq A] :
    MeasurableSet {z : (ℕ → A) × (ℕ → A) | Set.range z.1 ⊆ Set.range z.2} := by
  have hCoordinate (n m : ℕ) : MeasurableSet {z : (ℕ → A) × (ℕ → A) | z.1 n = z.2 m} := by
    have hFst : Measurable (fun z : (ℕ → A) × (ℕ → A) ↦ z.1 n) :=
      (measurable_pi_apply (X := fun _ : ℕ ↦ A) n).comp measurable_fst
    have hSnd : Measurable (fun z : (ℕ → A) × (ℕ → A) ↦ z.2 m) :=
      (measurable_pi_apply (X := fun _ : ℕ ↦ A) m).comp measurable_snd
    exact measurableSet_eq_fun hFst hSnd
  have hSet :
      {z : (ℕ → A) × (ℕ → A) | Set.range z.1 ⊆ Set.range z.2} =
        ⋂ n : ℕ, ⋃ m : ℕ, {z : (ℕ → A) × (ℕ → A) | z.1 n = z.2 m} := by
    ext z
    simpa only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_iUnion] using
      sequence_range_subset_iff z.1 z.2
  rw [hSet]
  exact MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun m ↦ hCoordinate n m

/-- Equality of sequence ranges is measurable whenever the target has measurable diagonal. -/
theorem measurableSet_countableRangeEquivalence {A : Type*} [MeasurableSpace A] [MeasurableEq A] :
    MeasurableSet {z : (ℕ → A) × (ℕ → A) | Set.range z.1 = Set.range z.2} := by
  have hForward := measurableSet_countableRangeSubset (A := A)
  have hBackward : MeasurableSet {z : (ℕ → A) × (ℕ → A) | Set.range z.2 ⊆ Set.range z.1} :=
    hForward.preimage (measurable_swap : Measurable (Prod.swap : (ℕ → A) × (ℕ → A) → _))
  have hSet :
      {z : (ℕ → A) × (ℕ → A) | Set.range z.1 = Set.range z.2} =
        {z : (ℕ → A) × (ℕ → A) | Set.range z.1 ⊆ Set.range z.2} ∩
        {z : (ℕ → A) × (ℕ → A) | Set.range z.2 ⊆ Set.range z.1} := by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.Subset.antisymm_iff]
  rw [hSet]
  exact hForward.inter hBackward

/-- On pairs of real sequences, equality of ranges is Borel for the product topology. -/
theorem borel_countableRangeEquivalence_real :
    @MeasurableSet ((ℕ → ℝ) × (ℕ → ℝ)) (borel ((ℕ → ℝ) × (ℕ → ℝ)))
      {z : (ℕ → ℝ) × (ℕ → ℝ) | Set.range z.1 = Set.range z.2} := by
  have hSpace : (inferInstance : MeasurableSpace ((ℕ → ℝ) × (ℕ → ℝ))) =
      borel ((ℕ → ℝ) × (ℕ → ℝ)) := BorelSpace.measurable_eq
  exact hSpace ▸ (measurableSet_countableRangeEquivalence (A := ℝ))

/-- A nonempty at-most-countable set has a sequence representative in the ambient universe. -/
theorem exists_ambientSequenceWithRange {A : Type*} {s : Set A}
    (hs : s.Countable) (hne : s.Nonempty) : ∃ x : ℕ → A, Set.range x = s := by
  obtain ⟨x, hx⟩ := hs.exists_eq_range hne
  exact ⟨x, hx.symm⟩

end Papers.DixmierSpectra260926319v2.Certificate
