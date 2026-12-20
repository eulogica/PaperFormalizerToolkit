module

public import Papers.DixmierSpectra260926319v2.Certificate.CHPairedOrdinalSchedule
public import Papers.DixmierSpectra260926319v2.Certificate.CHPairedQuotientTests
public import Papers.DixmierSpectra260926319v2.Certificate.CHOrdinalInitialSegments
public import Papers.DixmierSpectra260926319v2.Certificate.CHOrdinalCofinalSelection

/-!
# Alternating active stages below a countable limit

Choose one increasing sequence of actual predecessor stages. Its even
and odd subsequences remain cofinal and lie in the corresponding test
phases. Every selected stage has the greatest predecessor required by
the active successor construction.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set

universe u

/-- The cofinal sequence alternates the two actual quotient-test phases
below a nonzero limit stage. Each selected stage comes with its exact
greatest predecessor. -/
theorem exists_CHOrdinalAlternatingLimitSelection (α : CHOrdinalStage.{u})
    (hLimit : Order.IsSuccLimit α.val) :
    ∃ s : ℕ → Set.Iio α,
      StrictMono s ∧
      (∀ n, (s (2 * n)).val ∈ range (pairedLeftTestStage : CHOrdinalStage.{u} ↪ CHOrdinalStage.{u})) ∧
      (∀ n, (s (2 * n + 1)).val ∈ range (pairedRightTestStage : CHOrdinalStage.{u} ↪ CHOrdinalStage.{u})) ∧
      (∀ j, ∃ n, j < s (2 * n)) ∧
      (∀ j, ∃ n, j < s (2 * n + 1)) ∧
      ∃ last : ∀ n, Set.Iio (s n).val,
        (∀ n, (s n).val.val = Order.succ (last n).val.val) ∧
        ∀ n (j : Set.Iio (s n).val), j ≤ last n := by
  letI : Countable (Set.Iio α) := countable_ordinalInitialSegment α
  have hZero : (0 : Ordinal.{u}) < α.val := hLimit.bot_lt
  letI : Nonempty (Set.Iio α) := ⟨⟨⟨0, hZero.trans α.property⟩, hZero⟩⟩
  let L : Set (Set.Iio α) := {j | j.val ∈ range (pairedLeftTestStage : CHOrdinalStage.{u} ↪ CHOrdinalStage.{u})}
  let R : Set (Set.Iio α) := {j | j.val ∈ range (pairedRightTestStage : CHOrdinalStage.{u} ↪ CHOrdinalStage.{u})}
  have hL (a : Set.Iio α) : ∃ b, a < b ∧ b ∈ L := by
    have ha : a.val.val < α.val := a.property
    let b : Set.Iio α :=
      ⟨pairedLeftTestStage a.val, (pairedStageIndices_lt_of_isSuccLimit hLimit ha).1⟩
    exact ⟨b, ordinal_lt_pairedLeftStageIndex a.val.val, ⟨a.val, rfl⟩⟩
  have hR (a : Set.Iio α) : ∃ b, a < b ∧ b ∈ R := by
    have ha : a.val.val < α.val := a.property
    let b : Set.Iio α :=
      ⟨pairedRightTestStage a.val, (pairedStageIndices_lt_of_isSuccLimit hLimit ha).2⟩
    exact ⟨b, (ordinal_lt_pairedLeftStageIndex a.val.val).trans
      (pairedLeftStageIndex_lt_right a.val.val), ⟨a.val, rfl⟩⟩
  obtain ⟨s, hMono, hLeft, hRight, hLeftCofinal, hRightCofinal⟩ :=
    exists_alternating_cofinal_sequence L R hL hR
  have hSelectedSucc (n : ℕ) : ∃ β : Ordinal.{u}, (s n).val.val = Order.succ β := by
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn
    · have hIndex : 2 * (n / 2) = n := by
        simpa only [hn, zero_add] using Nat.mod_add_div n 2
      obtain ⟨β, hβ⟩ := hLeft (n / 2)
      have hVal : pairedLeftStageIndex β.val = (s (2 * (n / 2))).val.val :=
        congrArg Subtype.val hβ
      refine ⟨(2 : Ordinal) * β.val, ?_⟩
      rw [← hIndex]
      exact hVal.symm.trans (pairedLeftStageIndex_eq_succ β.val)
    · have hIndex : 2 * (n / 2) + 1 = n := calc
        _ = 1 + 2 * (n / 2) := Nat.add_comm _ _
        _ = n := by simpa only [hn] using Nat.mod_add_div n 2
      obtain ⟨β, hβ⟩ := hRight (n / 2)
      have hVal : pairedRightStageIndex β.val = (s (2 * (n / 2) + 1)).val.val :=
        congrArg Subtype.val hβ
      refine ⟨pairedLeftStageIndex β.val, ?_⟩
      rw [← hIndex]
      exact hVal.symm.trans (pairedRightStageIndex_eq_succ β.val)
  have hPredecessor (n : ℕ) :
      ∃ last : Set.Iio (s n).val,
        (s n).val.val = Order.succ last.val.val ∧ ∀ j, j ≤ last := by
    obtain ⟨β, hβ⟩ := hSelectedSucc n
    obtain ⟨b, hb, hbGreatest⟩ := ordinalInitialSegment_hasGreatest_of_succ (s n).val hβ
    exact ⟨b, hβ.trans (congrArg Order.succ hb.symm), hbGreatest⟩
  let last (n : ℕ) := Classical.choose (hPredecessor n)
  exact ⟨s, hMono, hLeft, hRight, hLeftCofinal, hRightCofinal, last,
    fun n => (Classical.choose_spec (hPredecessor n)).1,
    fun n => (Classical.choose_spec (hPredecessor n)).2⟩

end Papers.DixmierSpectra260926319v2.Certificate
