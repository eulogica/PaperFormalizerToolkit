module

public import Mathlib.Data.Countable.Defs
public import Mathlib.Order.Monotone.Basic
public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Tactic

/-!
# Alternating cofinal selections

From two strictly cofinal subsets of a countable linear order, construct one
strictly increasing sequence whose even and odd subsequences are separately
cofinal and land in the respective subsets. The ordinal specialization uses
the pinned cardinality calculation for `Iio η` below `ω₁`.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set
open scoped Cardinal Ordinal

/-- Alternately select from two strictly cofinal subsets of a countable
linear order, while keeping both subsequences cofinal. -/
theorem exists_alternating_cofinal_sequence
    {α : Type*} [LinearOrder α] [Countable α] [Nonempty α]
    (A B : Set α)
    (hA : ∀ a, ∃ b, a < b ∧ b ∈ A)
    (hB : ∀ a, ∃ b, a < b ∧ b ∈ B) :
    ∃ f : ℕ → α, StrictMono f ∧
      (∀ n, f (2 * n) ∈ A) ∧
      (∀ n, f (2 * n + 1) ∈ B) ∧
      (∀ a, ∃ n, a < f (2 * n)) ∧
      ∀ a, ∃ n, a < f (2 * n + 1) := by
  classical
  obtain ⟨enumerate, henumerate⟩ := exists_surjective_nat α
  let nextA (a : α) : α := Classical.choose (hA a)
  have nextA_spec (a : α) : a < nextA a ∧ nextA a ∈ A :=
    Classical.choose_spec (hA a)
  let nextB (a : α) : α := Classical.choose (hB a)
  have nextB_spec (a : α) : a < nextB a ∧ nextB a ∈ B :=
    Classical.choose_spec (hB a)
  let makePair (a : α) : α × α :=
    let x := nextA a
    (x, nextB x)
  let pair : ℕ → α × α :=
    Nat.rec (makePair (enumerate 0)) fun n prev =>
      makePair (max prev.2 (enumerate (n + 1)))
  have pair_zero : pair 0 = makePair (enumerate 0) := rfl
  have pair_succ (n : ℕ) :
      pair (n + 1) = makePair (max (pair n).2 (enumerate (n + 1))) := rfl
  have left_mem (n : ℕ) : (pair n).1 ∈ A := by
    cases n with
    | zero =>
        rw [pair_zero]
        change nextA (enumerate 0) ∈ A
        exact (nextA_spec _).2
    | succ n =>
        rw [pair_succ]
        change nextA (max (pair n).2 (enumerate (n + 1))) ∈ A
        exact (nextA_spec _).2
  have right_mem (n : ℕ) : (pair n).2 ∈ B := by
    cases n with
    | zero =>
        rw [pair_zero]
        change nextB (nextA (enumerate 0)) ∈ B
        exact (nextB_spec _).2
    | succ n =>
        rw [pair_succ]
        change nextB (nextA (max (pair n).2 (enumerate (n + 1)))) ∈ B
        exact (nextB_spec _).2
  have within_pair (n : ℕ) : (pair n).1 < (pair n).2 := by
    cases n with
    | zero =>
        rw [pair_zero]
        exact (nextB_spec (nextA (enumerate 0))).1
    | succ n =>
        rw [pair_succ]
        exact (nextB_spec (nextA (max (pair n).2 (enumerate (n + 1))))).1
  have between_pairs (n : ℕ) : (pair n).2 < (pair (n + 1)).1 := by
    rw [pair_succ]
    change (pair n).2 < nextA (max (pair n).2 (enumerate (n + 1)))
    exact (le_max_left _ _).trans_lt (nextA_spec _).1
  have seed_lt (n : ℕ) : enumerate n < (pair n).1 := by
    cases n with
    | zero =>
        rw [pair_zero]
        exact (nextA_spec _).1
    | succ n =>
        rw [pair_succ]
        exact (le_max_right _ _).trans_lt (nextA_spec _).1
  let f : ℕ → α := fun n =>
    if n % 2 = 0 then (pair (n / 2)).1 else (pair (n / 2)).2
  have f_even (n : ℕ) : f (2 * n) = (pair n).1 := by
    have hmod : (2 * n) % 2 = 0 := by omega
    have hdiv : (2 * n) / 2 = n := by omega
    simp [f, hmod, hdiv]
  have f_odd (n : ℕ) : f (2 * n + 1) = (pair n).2 := by
    have hmod : (2 * n + 1) % 2 ≠ 0 := by omega
    have hdiv : (2 * n + 1) / 2 = n := by omega
    simp [f, hmod, hdiv]
  have hStep (n : ℕ) : f n < f (n + 1) := by
    by_cases h : n % 2 = 0
    · let k := n / 2
      have hn : n = 2 * k := by dsimp [k]; omega
      rw [hn, f_even, f_odd]
      exact within_pair k
    · let k := n / 2
      have hn : n = 2 * k + 1 := by dsimp [k]; omega
      have hn' : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
      rw [hn, hn', f_odd, f_even]
      exact between_pairs k
  have hfStrict : StrictMono f := strictMono_nat_of_lt_succ hStep
  have hASequence (n : ℕ) : f (2 * n) ∈ A := by
    rw [f_even]
    exact left_mem n
  have hBSequence (n : ℕ) : f (2 * n + 1) ∈ B := by
    rw [f_odd]
    exact right_mem n
  have hACofinal (a : α) : ∃ n, a < f (2 * n) := by
    obtain ⟨n, hn⟩ := henumerate a
    refine ⟨n, ?_⟩
    rw [f_even, ← hn]
    exact seed_lt n
  have hBCofinal (a : α) : ∃ n, a < f (2 * n + 1) := by
    obtain ⟨n, hn⟩ := henumerate a
    refine ⟨n, ?_⟩
    rw [f_odd, ← hn]
    exact (seed_lt n).trans (within_pair n)
  exact ⟨f, hfStrict, hASequence, hBSequence, hACofinal, hBCofinal⟩

/-- Below the first uncountable ordinal, a strict limit ordinal has a
countable, inhabited initial segment, so the alternating selection theorem
applies to any two strictly cofinal subsets of that segment. -/
theorem exists_alternating_cofinal_sequence_below_countable_limit
    (η : Ordinal) (hLimit : Order.IsSuccLimit η) (hη : η < ω₁)
    (A B : Set (Set.Iio η))
    (hA : ∀ a, ∃ b, a < b ∧ b ∈ A)
    (hB : ∀ a, ∃ b, a < b ∧ b ∈ B) :
    ∃ f : ℕ → Set.Iio η, StrictMono f ∧
      (∀ n, f (2 * n) ∈ A) ∧
      (∀ n, f (2 * n + 1) ∈ B) ∧
      (∀ a, ∃ n, a < f (2 * n)) ∧
      ∀ a, ∃ n, a < f (2 * n + 1) := by
  letI : Countable (Set.Iio η) := by
    apply Cardinal.mk_le_aleph0_iff.mp
    rw [Cardinal.mk_Iio_ordinal, Cardinal.lift_le_aleph0]
    exact Cardinal.lt_aleph_one_iff.mp (Cardinal.lt_omega_iff_card_lt.mp hη)
  letI : Nonempty (Set.Iio η) :=
    ⟨⟨0, by simpa using Ordinal.natCast_lt_of_isSuccLimit hLimit 0⟩⟩
  exact exists_alternating_cofinal_sequence A B hA hB

end Papers.DixmierSpectra260926319v2.Certificate

end
