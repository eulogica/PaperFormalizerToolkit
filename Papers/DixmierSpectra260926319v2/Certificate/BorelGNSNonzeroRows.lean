module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.Data.Finset.Range

/-!
# Measurable enumeration of the nonzero Gram rows

The rank of a nonzero row counts the preceding nonzero rows. Every
available rank picks exactly one raw index; whether a rank is available
is a measurable condition on a measurable sequence of Gram diagonals.
-/

@[expose] public section

open scoped BigOperators Classical

namespace Papers.DixmierSpectra260926319v2.Certificate

variable {X : Type*}

/-- The number of nonzero rows strictly before the raw index. -/
noncomputable def nonzeroGramRowRank (q : X → ℕ → ℂ) (x : X) (n : ℕ) : ℕ := by
  classical
  exact ∑ i ∈ Finset.range n, if q x i = 0 then 0 else 1

/-- Passing one raw index increments the rank exactly for a nonzero row. -/
theorem nonzeroGramRowRank_succ (q : X → ℕ → ℂ) (x : X) (n : ℕ) :
    nonzeroGramRowRank q x (n + 1) =
      nonzeroGramRowRank q x n + (if q x n = 0 then 0 else 1) := by
  classical
  simp only [nonzeroGramRowRank, Finset.sum_range_succ]

/-- The preceding count is monotone in the raw index. -/
theorem monotone_nonzeroGramRowRank (q : X → ℕ → ℂ) (x : X) :
    Monotone (nonzeroGramRowRank q x) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [nonzeroGramRowRank_succ]
  omega

/-- The raw index marks a nonzero row of the given rank. -/
def nonzeroGramRowAtRank (q : X → ℕ → ℂ) (x : X) (k n : ℕ) : Prop :=
  q x n ≠ 0 ∧ nonzeroGramRowRank q x n = k

/-- Two nonzero rows of the same rank have the same raw index. -/
theorem nonzeroGramRowAtRank_unique (q : X → ℕ → ℂ) (x : X) {k n m : ℕ}
    (hn : nonzeroGramRowAtRank q x k n) (hm : nonzeroGramRowAtRank q x k m) : n = m := by
  have hOrdered {i j : ℕ} (hi : nonzeroGramRowAtRank q x k i)
      (hj : nonzeroGramRowAtRank q x k j) (hij : i < j) : False := by
    have hle := monotone_nonzeroGramRowRank q x (Nat.succ_le_of_lt hij)
    rw [nonzeroGramRowRank_succ, if_neg hi.1, hi.2, hj.2] at hle
    omega
  rcases lt_trichotomy n m with h | h | h
  · exact (hOrdered hn hm h).elim
  · exact h
  · exact (hOrdered hm hn h).elim

/-- Every rank below a prefix count is attained in that prefix. -/
theorem exists_nonzeroGramRowAtRank_of_lt_rank (q : X → ℕ → ℂ) (x : X) (k n : ℕ)
    (hk : k < nonzeroGramRowRank q x n) :
    ∃ i, i < n ∧ nonzeroGramRowAtRank q x k i := by
  classical
  induction n with
  | zero => simp [nonzeroGramRowRank] at hk
  | succ n ih =>
    by_cases hPrev : k < nonzeroGramRowRank q x n
    · obtain ⟨i, hi, hRank⟩ := ih hPrev
      exact ⟨i, hi.trans (Nat.lt_succ_self n), hRank⟩
    · have hNZ : q x n ≠ 0 := by
        intro hz
        rw [nonzeroGramRowRank_succ, if_pos hz, add_zero] at hk
        exact hPrev hk
      rw [nonzeroGramRowRank_succ, if_neg hNZ] at hk
      exact ⟨n, Nat.lt_succ_self n, hNZ, by omega⟩

/-- Parameters for which a nonzero row of the given rank exists. -/
def nonzeroGramRowRankDomain (q : X → ℕ → ℂ) (k : ℕ) : Set X :=
  {x | ∃ n, nonzeroGramRowAtRank q x k n}

/-- If a rank exists, every smaller rank exists. -/
theorem antitone_nonzeroGramRowRankDomain (q : X → ℕ → ℂ) :
    Antitone (nonzeroGramRowRankDomain q) := by
  intro k l hkl x hx
  obtain ⟨n, hn⟩ := hx
  rcases lt_or_eq_of_le hkl with hlt | hEq
  · obtain ⟨i, _, hi⟩ := exists_nonzeroGramRowAtRank_of_lt_rank q x k n (by
      simpa only [hn.2] using hlt)
    exact ⟨i, hi⟩
  · subst l
    exact ⟨n, hn⟩

/-- The first raw index realizing the requested rank, on its exact domain. -/
noncomputable def nonzeroGramRowIndex (q : X → ℕ → ℂ) (k : ℕ)
    (x : nonzeroGramRowRankDomain q k) : ℕ := by
  classical
  exact Nat.find x.property

/-- The chosen raw index is a nonzero row at the required rank. -/
theorem nonzeroGramRowIndex_spec (q : X → ℕ → ℂ) (k : ℕ)
    (x : nonzeroGramRowRankDomain q k) :
    nonzeroGramRowAtRank q x.val k (nonzeroGramRowIndex q k x) := by
  classical
  exact Nat.find_spec x.property

/-- The selection covers every nonzero raw index at its rank. -/
theorem nonzeroGramRowIndex_eq_iff (q : X → ℕ → ℂ) (k : ℕ)
    (x : nonzeroGramRowRankDomain q k) (n : ℕ) :
    nonzeroGramRowIndex q k x = n ↔ nonzeroGramRowAtRank q x.val k n := by
  constructor
  · intro h
    rw [← h]
    exact nonzeroGramRowIndex_spec q k x
  · exact nonzeroGramRowAtRank_unique q x.val (nonzeroGramRowIndex_spec q k x)

/-- Parameters with exactly the ranks strictly below `d`. -/
def nonzeroGramRowFiniteDomain (q : X → ℕ → ℂ) (d : ℕ) : Set X :=
  {x | ∀ k, x ∈ nonzeroGramRowRankDomain q k ↔ k < d}

/-- Parameters with every rank present. -/
def nonzeroGramRowInfiniteDomain (q : X → ℕ → ℂ) : Set X :=
  ⋂ k, nonzeroGramRowRankDomain q k

section Measurability

variable [MeasurableSpace X] {q : X → ℕ → ℂ}
  (hq : ∀ n, Measurable (fun x => q x n))

include hq

/-- Every prefix count is measurable. -/
theorem measurable_nonzeroGramRowRank (n : ℕ) :
    Measurable (fun x => nonzeroGramRowRank q x n) := by
  classical
  unfold nonzeroGramRowRank
  apply Finset.measurable_fun_sum
  intro i _
  exact Measurable.ite (measurableSet_eq_fun (hq i) measurable_const)
    measurable_const measurable_const

/-- Whether a row is nonzero at a prescribed rank is measurable. -/
theorem measurableSet_nonzeroGramRowAtRank (k n : ℕ) :
    MeasurableSet {x | nonzeroGramRowAtRank q x k n} :=
  (measurableSet_eq_fun (hq n) measurable_const).compl.inter
    (measurableSet_eq_fun (measurable_nonzeroGramRowRank hq n) measurable_const)

/-- The existence of each requested rank is measurable. -/
theorem measurableSet_nonzeroGramRowRankDomain (k : ℕ) :
    MeasurableSet (nonzeroGramRowRankDomain q k) := by
  have hDomain : nonzeroGramRowRankDomain q k = ⋃ n, {x | nonzeroGramRowAtRank q x k n} := by
    ext x
    rw [Set.mem_iUnion] <;> rfl
  rw [hDomain]
  exact MeasurableSet.iUnion fun n => measurableSet_nonzeroGramRowAtRank hq k n

/-- The least-index map is measurable on its rank domain. -/
theorem measurable_nonzeroGramRowIndex (k : ℕ) :
    Measurable (nonzeroGramRowIndex q k) := by
  classical
  exact measurable_find (fun x : nonzeroGramRowRankDomain q k => x.property)
    (fun n => (measurableSet_nonzeroGramRowAtRank hq k n).preimage measurable_subtype_coe)

/-- The finite exact rank strata are measurable. -/
theorem measurableSet_nonzeroGramRowFiniteDomain (d : ℕ) :
    MeasurableSet (nonzeroGramRowFiniteDomain q d) := by
  classical
  let C (k : ℕ) := if k < d then nonzeroGramRowRankDomain q k
    else (nonzeroGramRowRankDomain q k)ᶜ
  have hC : nonzeroGramRowFiniteDomain q d = ⋂ k, C k := by
    ext x
    change (∀ k, x ∈ nonzeroGramRowRankDomain q k ↔ k < d) ↔ x ∈ ⋂ k, C k
    rw [Set.mem_iInter]
    constructor
    · intro h k
      by_cases hk : k < d
      · simpa only [C, if_pos hk] using (h k).mpr hk
      · simpa only [C, if_neg hk, Set.mem_compl_iff] using (fun hx => hk ((h k).mp hx))
    · intro h k
      by_cases hk : k < d
      · have hMem : x ∈ nonzeroGramRowRankDomain q k := by simpa only [C, if_pos hk] using h k
        exact ⟨fun _ => hk, fun _ => hMem⟩
      · have hNot : x ∉ nonzeroGramRowRankDomain q k := by
          simpa only [C, if_neg hk, Set.mem_compl_iff] using h k
        exact ⟨fun hx => (hNot hx).elim, fun hx => (hk hx).elim⟩
  rw [hC]
  apply MeasurableSet.iInter
  intro k
  by_cases hk : k < d
  · simpa only [C, if_pos hk] using measurableSet_nonzeroGramRowRankDomain hq k
  · simpa only [C, if_neg hk] using (measurableSet_nonzeroGramRowRankDomain hq k).compl

/-- The infinite rank stratum is measurable. -/
theorem measurableSet_nonzeroGramRowInfiniteDomain :
    MeasurableSet (nonzeroGramRowInfiniteDomain q) :=
  MeasurableSet.iInter (measurableSet_nonzeroGramRowRankDomain hq)

end Measurability

end Papers.DixmierSpectra260926319v2.Certificate
