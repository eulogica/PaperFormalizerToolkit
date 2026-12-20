module

public import Papers.ComplexityPolishSubgroups20261115.TTheoremComplexity
public import Papers.ComplexityPolishSubgroups20261115.Helpers.CountableOrdinalFiniteTail

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Order BorelHierarchy FractionalOrdinal CosetComplexity
open scoped Ordinal

/-- The nonselfdual class in the last column of the fractional pointclass
table. Each constructor includes the exclusion of the corresponding dual. -/
inductive ExactFractionalPointclass (X : Type*) [TopologicalSpace X] (A : Set X) :
    FractionalOrdinal → Prop where
  | whole (a : CountableOrdinal) (h : IsPi X (wholeRank a) A)
      (hDual : ¬ IsSigma X (wholeRank a) A) : ExactFractionalPointclass X A (whole a)
  | nonsuccessorHalf (a : CountableOrdinal) (ha : ¬ ∃ b : Ordinal.{0}, a.val = b + 1)
      (h : IsSigma X (successorRank a.val) A)
      (hDual : ¬ IsPi X (successorRank a.val) A) : ExactFractionalPointclass X A (half a)
  | nonsuccessorUpper (a : CountableOrdinal) (ha : ¬ ∃ b : Ordinal.{0}, a.val = b + 1)
      (h : IsDifferencePi X (successorRank a.val) A)
      (hDual : ¬ IsDifferencePi X (successorRank a.val) Aᶜ) : ExactFractionalPointclass X A (upper a)
  | successorLower (a : CountableOrdinal) (ha : ∃ b : Ordinal.{0}, a.val = b + 1)
      (h : IsSigma X (successorRank a.val) A)
      (hDual : ¬ IsPi X (successorRank a.val) A) : ExactFractionalPointclass X A (lower a ha)
  | successorHalf (a : CountableOrdinal) (ha : ∃ b : Ordinal.{0}, a.val = b + 1)
      (h : IsDifferencePi X (successorRank a.val) A)
      (hDual : ¬ IsDifferencePi X (successorRank a.val) Aᶜ) : ExactFractionalPointclass X A (half a)

private theorem nonsuccessor_of_base (a : CountableOrdinal) (ha : a.val = 0 ∨ IsSuccLimit a.val) :
    ¬ ∃ b : Ordinal.{0}, a.val = b + 1 := by
  rintro ⟨b, hb⟩
  rcases ha with h0 | hL
  · exact (ne_of_gt ((show (0 : Ordinal.{0}) ≤ b from bot_le).trans_lt (lt_add_one b)))
      (hb.symm.trans h0)
  · have h := hL.succ_lt (hb ▸ lt_add_one b)
    exact (lt_irrefl a.val) (by simpa only [succ_eq_add_one, ← hb] using h)

/-- The upper assertion in the introductory classification, in terms of the
actual least index and the exact printed pointclass. -/
theorem exactFractionalPointclass_cosetBorelIndex {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [PolishSpace G] (H : PolishSubgroup G)
    (hNonopen : ¬ IsOpen (H.subgroup : Set G)) :
    IsDeltaIndex (cosetBorelIndex H) ∧
      ExactFractionalPointclass G (H.subgroup : Set G) (cosetBorelIndex H) := by
  let _ : MeasurableSpace G := borel G
  let _ : BorelSpace G := ⟨rfl⟩
  refine ⟨borelIndex_isDeltaIndex G _ H.borel_carrier, ?_⟩
  obtain ⟨r, hr, _⟩ := exists_soleckiRank_stage_eq H
  obtain ⟨a, n, ha, hTail⟩ := r.exists_limitBase_add_nat
  have hRank := hr.symm.trans hTail
  have hNo := nonsuccessor_of_base a ha
  have hCases := theorem_complexity H hNonopen a ha n hRank
  cases n with
  | zero =>
    obtain ⟨hi, hp, hs⟩ := hCases.1 rfl
    rw [hi]
    exact .whole a (by simpa only [wholeRank, if_neg hNo] using hp)
      (by simpa only [wholeRank, if_neg hNo] using hs)
  | succ m =>
    obtain ⟨hPi, hD, hA, hLater, _⟩ := hCases.2 (Nat.succ_le_succ (Nat.zero_le _))
    let d := finiteStageIndex a m
    by_cases hDiff : sourceInStageDifferencePi H d 2
    · by_cases hSmall : sourceInStageSigma H d 2
      · cases m with
        | zero =>
          obtain ⟨hi, hp, hs⟩ := hA rfl hSmall
          rw [hi]
          exact .nonsuccessorHalf a hNo hp hs
        | succ k =>
          let earlier := finiteStageIndex a k
          have hCut : k.succ.succ - 2 = k := by omega
          have hSucc : ∃ b : Ordinal.{0}, (finiteStageIndex a k.succ).val = b + 1 := by
            exact ⟨earlier.val, by rw [finiteStageIndex_succ, CountableOrdinal.succ_val]⟩
          obtain ⟨hEarlier, hOther⟩ := hLater (show 2 ≤ k.succ.succ by omega) hSmall
          by_cases hTest : sourceInStageSigma H earlier 3
          · obtain ⟨hi, hp, hs⟩ := hEarlier (by
              change sourceInStageSigma H (finiteStageIndex a (k.succ.succ - 2)) 3
              rw [hCut]
              exact hTest)
            rw [hi, hCut]
            change ExactFractionalPointclass G _ (lower earlier.succ ⟨earlier.val, rfl⟩)
            rw [Nat.succ_sub_one, finiteStageIndex_succ] at hp hs
            exact .successorLower _ _ hp hs
          · obtain ⟨hi, hp, hs⟩ := hOther (by
              change ¬ sourceInStageSigma H (finiteStageIndex a (k.succ.succ - 2)) 3
              rw [hCut]
              exact hTest)
            rw [hi]
            exact .successorHalf _ hSucc hp hs
      · obtain ⟨hp, hs, hOne, hAbove⟩ := hD hDiff hSmall
        cases m with
        | zero =>
          rw [hOne rfl]
          exact .nonsuccessorUpper a hNo
            (by simpa only [Nat.succ_sub_one, finiteStageIndex_zero] using hp)
            (by simpa only [Nat.succ_sub_one, finiteStageIndex_zero] using hs)
        | succ k =>
          rw [hAbove (by omega)]
          exact .successorHalf _ ⟨(finiteStageIndex a k).val, by
            rw [Nat.succ_sub_one, finiteStageIndex_succ, CountableOrdinal.succ_val]⟩ hp hs
    · obtain ⟨hi, hp, hs⟩ := hPi hDiff
      rw [hi]
      have hSucc : ∃ b : Ordinal.{0}, (finiteStageIndex a m.succ).val = b + 1 :=
        ⟨d.val, by rw [finiteStageIndex_succ, CountableOrdinal.succ_val]⟩
      exact .whole _ (by simpa only [wholeRank, if_pos hSucc] using hp)
        (by simpa only [wholeRank, if_pos hSucc] using hs)

end Papers.ComplexityPolishSubgroups20261115
