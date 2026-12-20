module

public import Papers.DixmierSpectra260926319v2.Certificate.BorelGNSDimensionStratum

/-!
# The measurable dimension partition of the pure-state carrier

The first missing residual rank is the finite Hilbert dimension. If
there is no missing rank the dimension is infinite. A pure-state GNS
space contains a unit cyclic vector, so dimension zero cannot occur.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Toolkit.Tricks.Analysis.Normed

universe u

variable {A : Type u} [CStarAlgebra A]

local notation "Pure" => {f : WeakDual ℂ A // IsPureState f}

/-- The tag `some n` denotes dimension `n + 1`, and `none` denotes infinite dimension. -/
def pureStateGNSPositiveDimensionStratum (a : ℕ → A) : Option ℕ → Set Pure
  | some n => nonzeroGramRowFiniteDomain (pureStateGNSGramDiagonal a) (n + 1)
  | none => nonzeroGramRowInfiniteDomain (pureStateGNSGramDiagonal a)

/-- A cyclic GNS space of a pure state cannot have rank zero. -/
theorem pureStateGNS_not_mem_zero_dimension (a : ℕ → A) (ha : DenseRange a)
    (f : Pure) : f ∉ nonzeroGramRowFiniteDomain (pureStateGNSGramDiagonal a) 0 := by
  intro hf
  let d := pureStateGNS f
  let e := pureStateGNSFiniteRankEquiv a f hf
  let b := pureStateGNSResidualHilbertBasis d a ha
  have hCoordinate : b.repr d.vector = b.repr 0 := by
    apply Subtype.ext
    funext i
    exact Fin.elim0 (e i)
  have hVec : d.vector = 0 := b.repr.injective hCoordinate
  have hNorm := d.norm_vector
  rw [hVec, norm_zero] at hNorm
  exact zero_ne_one hNorm

/-- The finite positive and infinite dimension strata exhaust the pure states. -/
theorem pureStateGNSPositiveDimensionStratum_cover (a : ℕ → A) (ha : DenseRange a) :
    (⋃ i, pureStateGNSPositiveDimensionStratum a i) = Set.univ := by
  classical
  apply Set.eq_univ_of_forall
  intro f
  let q := pureStateGNSGramDiagonal a
  by_cases hAll : ∀ n, f ∈ nonzeroGramRowRankDomain q n
  · exact Set.mem_iUnion.mpr ⟨none, Set.mem_iInter.mpr hAll⟩
  have hMissing : ∃ n, f ∉ nonzeroGramRowRankDomain q n := not_forall.mp hAll
  let d := Nat.find hMissing
  have hd : f ∉ nonzeroGramRowRankDomain q d := Nat.find_spec hMissing
  have hDim : f ∈ nonzeroGramRowFiniteDomain q d := by
    change ∀ n, f ∈ nonzeroGramRowRankDomain q n ↔ n < d
    intro n
    constructor
    · intro hn
      by_contra h
      exact hd (antitone_nonzeroGramRowRankDomain q (le_of_not_gt h) hn)
    · intro hn
      by_contra h
      exact (not_le_of_gt hn) (Nat.find_min' hMissing h)
  have hdPos : d ≠ 0 := by
    intro h0
    rw [h0] at hDim
    exact pureStateGNS_not_mem_zero_dimension a ha f hDim
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hdPos
  refine Set.mem_iUnion.mpr ⟨some n, ?_⟩
  change f ∈ nonzeroGramRowFiniteDomain q n.succ
  rw [← hn]
  exact hDim

/-- Distinct dimension strata have empty intersection. -/
theorem pureStateGNSPositiveDimensionStratum_eq_of_mem (a : ℕ → A) {f : Pure}
    {i j : Option ℕ} (hi : f ∈ pureStateGNSPositiveDimensionStratum a i)
    (hj : f ∈ pureStateGNSPositiveDimensionStratum a j) : i = j := by
  let q := pureStateGNSGramDiagonal a
  have hCross (n : ℕ) (hFinite : f ∈ nonzeroGramRowFiniteDomain q (n + 1))
      (hInfinite : f ∈ nonzeroGramRowInfiniteDomain q) : False :=
    (Nat.lt_irrefl (n + 1)) ((hFinite (n + 1)).mp (Set.mem_iInter.mp hInfinite (n + 1)))
  have hLt {n m : ℕ} (hn : f ∈ nonzeroGramRowFiniteDomain q (n + 1))
      (hm : f ∈ nonzeroGramRowFiniteDomain q (m + 1)) (h : n < m) : False :=
    (Nat.lt_irrefl (n + 1)) ((hn (n + 1)).mp ((hm (n + 1)).mpr (Nat.succ_lt_succ h)))
  cases i with
  | none =>
      cases j with
      | none => rfl
      | some m => exact (hCross m hj hi).elim
  | some n =>
      cases j with
      | none => exact (hCross n hi hj).elim
      | some m =>
          rcases lt_trichotomy n m with h | h | h
          · exact (hLt hi hj h).elim
          · exact congrArg some h
          · exact (hLt hj hi h).elim

/-- Each part of the dimension partition is Borel in the weak-star space. -/
theorem measurableSet_pureStateGNSPositiveDimensionStratum [MeasurableSpace Pure] [BorelSpace Pure]
    (a : ℕ → A) (i : Option ℕ) : MeasurableSet (pureStateGNSPositiveDimensionStratum a i) := by
  cases i with
  | none => exact measurableSet_nonzeroGramRowInfiniteDomain (measurable_pureStateGNSGramDiagonal a)
  | some n => exact
      measurableSet_nonzeroGramRowFiniteDomain (measurable_pureStateGNSGramDiagonal a) (n + 1)

end Papers.DixmierSpectra260926319v2.Certificate
