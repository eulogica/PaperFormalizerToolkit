module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.Relativize
public import Papers.ComplexityPolishSubgroups20261115.Foundations.BorelOperations
public import Papers.ComplexityPolishSubgroups20261115.Foundations.BorelMonotonicity
public import Papers.ComplexityPolishSubgroups20261115.Foundations.BorelRelationRank
public import Mathlib.Data.Nat.Pairing

/-!
# Universal sets for the additive Borel classes

For every positive countable ordinal `a` and every second countable space `X` there is a set of
class `Σ⁰ₐ` in the product of the Baire space and `X` whose sections are exactly the sets of class
`Σ⁰ₐ` in `X`. The diagonal argument then gives a subset of the Baire space of class `Σ⁰ₐ` that is
not of class `Π⁰ₐ`.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.BorelHierarchy

open Set TopologicalSpace
open scoped Ordinal

/-- The `n`-th column of a sequence, for the pairing of natural numbers. -/
def column (n : ℕ) (c : ℕ → ℕ) : ℕ → ℕ := fun k ↦ c (Nat.pair n k)

theorem continuous_column (n : ℕ) : Continuous (column n) :=
  continuous_pi fun k ↦ continuous_apply (Nat.pair n k)

/-- Sequences can be prescribed column by column. -/
theorem exists_column_eq (d : ℕ → ℕ → ℕ) : ∃ c : ℕ → ℕ, ∀ n, column n c = d n :=
  ⟨fun m ↦ d m.unpair.1 m.unpair.2, fun n ↦ by funext k; simp [column]⟩

universe u

variable (X : Type u) [TopologicalSpace X] [SecondCountableTopology X]

/-- A universal open set. -/
theorem exists_universal_open :
    ∃ U : Set ((ℕ → ℕ) × X), IsOpen U ∧
      ∀ A : Set X, IsOpen A → ∃ c : ℕ → ℕ, {x | (c, x) ∈ U} = A := by
  classical
  obtain ⟨b, hb⟩ := ((countable_countableBasis X).insert ∅).exists_eq_range
    (insert_nonempty ∅ _)
  have hbOpen (n : ℕ) : IsOpen (b n) := by
    have hn : b n ∈ insert ∅ (countableBasis X) := hb ▸ mem_range_self n
    rcases hn with hn | hn
    · rw [hn]; exact isOpen_empty
    · exact isOpen_of_mem_countableBasis hn
  refine ⟨⋃ n, ⋃ m, {p | p.1 n = m ∧ p.2 ∈ b m}, ?_, fun A hA ↦ ?_⟩
  · refine isOpen_iUnion fun n ↦ isOpen_iUnion fun m ↦ ?_
    have hc : Continuous fun p : (ℕ → ℕ) × X ↦ p.1 n := (continuous_apply n).comp continuous_fst
    exact ((isOpen_discrete ({m} : Set ℕ)).preimage hc).inter
      ((hbOpen m).preimage continuous_snd)
  · refine ⟨fun n ↦ if b n ⊆ A then n else (show ∃ m, b m = ∅ from
      (hb ▸ mem_insert ∅ _ : ∅ ∈ range b)).choose, ?_⟩
    ext x
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨n, m, hnm, hx⟩
      split_ifs at hnm with h
      · subst hnm; exact h hx
      · have h0 := (show ∃ m, b m = ∅ from
          (hb ▸ mem_insert ∅ _ : ∅ ∈ range b)).choose_spec
        rw [← hnm, h0] at hx
        exact hx.elim
    · intro hx
      obtain ⟨V, hV, hxV, hVA⟩ :=
        (isBasis_countableBasis X).exists_subset_of_mem_open hx hA
      obtain ⟨n, rfl⟩ : V ∈ range b := hb ▸ mem_insert_of_mem _ hV
      exact ⟨n, n, if_pos hVA, hxV⟩

/-- The existence of a universal set of class `Σ⁰ₐ` for the subsets of `X`.
[The ordinal is positive](hyp:ha0) and [countable](hyp:ha).
[Some set of class Σ⁰ₐ in the product has every set of class Σ⁰ₐ in X as a section](goal). -/
theorem exists_universal_sigma {a : Ordinal.{0}} (ha0 : 0 < a) (ha : a < ω₁) :
    ∃ U : Set ((ℕ → ℕ) × X), IsSigma ((ℕ → ℕ) × X) a U ∧
      ∀ A : Set X, IsSigma X a A → ∃ c : ℕ → ℕ, {x | (c, x) ∈ U} = A := by
  classical
  induction a using WellFoundedLT.induction with
  | ind a ih =>
  rcases eq_or_lt_of_le (Order.one_le_iff_pos.mpr ha0) with h1 | h1
  · subst h1
    obtain ⟨U, hU, h⟩ := exists_universal_open X
    exact ⟨U, IsSigma.openSet hU, fun A hA ↦ h A ((isSigma_one_iff X).mp hA)⟩
  · have hcount : Countable (Iio a) :=
      CountableStructures.countable_predecessors ⟨a, ha⟩
    have hcount' : (Ioo 0 a).Countable :=
      (to_countable (Iio a)).mono fun x hx ↦ hx.2
    obtain ⟨e, he⟩ := hcount'.exists_eq_range ⟨1, zero_lt_one, h1⟩
    have hmem (n : ℕ) : e n ∈ Ioo 0 a := he ▸ mem_range_self n
    choose U hU hsec using fun n ↦ ih (e n) (hmem n).2 (hmem n).1 ((hmem n).2.trans ha)
    -- the index `n` stands for the pair of a level and a position in the union
    let V (n : ℕ) : Set ((ℕ → ℕ) × X) := {p | (column n p.1, p.2) ∉ U n.unpair.1}
    refine ⟨⋃ n, V n, IsSigma.lowerUnion (fun n ↦ e n.unpair.1) V (fun n ↦ hmem _) ?_, ?_⟩
    · intro n
      have hc : Continuous fun p : (ℕ → ℕ) × X ↦ (column n p.1, p.2) :=
        ((continuous_column n).comp continuous_fst).prodMk continuous_snd
      have h := IsSigma.preimage (hU n.unpair.1) hc
      have hEq : (V n)ᶜ = (fun p : (ℕ → ℕ) × X ↦ (column n p.1, p.2)) ⁻¹' U n.unpair.1 := by
        ext p; simp [V]
      rwa [hEq]
    · intro A hA
      obtain ⟨F, q, hF, rfl⟩ := hA.exists_iUnion_lowerPi h1
      let D (n : ℕ) : Set X := if q n.unpair.2 = e n.unpair.1 then F n.unpair.2 else ∅
      have hD (n : ℕ) : IsSigma X (e n.unpair.1) (D n)ᶜ := by
        by_cases h : q n.unpair.2 = e n.unpair.1
        · have h2 : IsSigma X (q n.unpair.2) (F n.unpair.2)ᶜ := (hF n.unpair.2).2.2
          simpa only [D, if_pos h, h] using h2
        · simpa only [D, if_neg h, compl_empty] using IsSigma.univ_of_pos (hmem n.unpair.1).1
      choose d hd using fun n ↦ hsec n.unpair.1 _ (hD n)
      obtain ⟨c, hc⟩ := exists_column_eq d
      refine ⟨c, ?_⟩
      ext x
      simp only [mem_ofPred_eq, mem_iUnion, V, hc]
      have hiff (n : ℕ) : (d n, x) ∉ U n.unpair.1 ↔ x ∈ D n := by
        rw [← not_iff_not, not_not]
        exact Set.ext_iff.mp (hd n) x
      simp only [hiff]
      constructor
      · rintro ⟨n, hn⟩
        by_cases h : q n.unpair.2 = e n.unpair.1
        · exact ⟨_, by simpa only [D, if_pos h] using hn⟩
        · simp only [D, if_neg h, mem_empty_iff_false] at hn
      · rintro ⟨k, hk⟩
        obtain ⟨i, hi⟩ : q k ∈ range e := he ▸ ⟨(hF k).1, (hF k).2.1⟩
        exact ⟨Nat.pair i k, by simpa [D, hi] using hk⟩

/-- The additive classes of the Baire space are not closed under complements.
[The ordinal is positive](hyp:ha0) and [countable](hyp:ha).
[Some subset of the Baire space is of class Σ⁰ₐ and not of class Π⁰ₐ](goal). -/
theorem exists_sigma_not_pi {a : Ordinal.{0}} (ha0 : 0 < a) (ha : a < ω₁) :
    ∃ D : Set (ℕ → ℕ), IsSigma (ℕ → ℕ) a D ∧ ¬ IsPi (ℕ → ℕ) a D := by
  obtain ⟨U, hU, h⟩ := exists_universal_sigma (ℕ → ℕ) ha0 ha
  refine ⟨(fun c ↦ (c, c)) ⁻¹' U, hU.preimage (continuous_id.prodMk continuous_id), fun hPi ↦ ?_⟩
  obtain ⟨c, hc⟩ := h _ hPi
  have := Set.ext_iff.mp hc c
  simp only [mem_ofPred_eq, mem_compl_iff, mem_preimage] at this
  tauto

end Papers.ComplexityPolishSubgroups20261115.BorelHierarchy

#print axioms Papers.ComplexityPolishSubgroups20261115.BorelHierarchy.exists_sigma_not_pi
