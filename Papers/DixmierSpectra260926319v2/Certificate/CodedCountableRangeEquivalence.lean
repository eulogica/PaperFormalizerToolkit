module

public import Papers.DixmierSpectra260926319v2.Certificate.BorelCodeArithmeticMeasurability

/-!
# An arithmetic code for equality of ranges

A pair of packed sequences of reals has equal ranges precisely when the
arithmetic sentence below holds. Each real is represented by its number
coordinates, and the pairing function indexes the columns.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic

def unpackRangeSequence (code : Fin 2 → ℕ → ℕ) (side : Fin 2) (index bit : ℕ) : ℕ :=
  code side (Nat.pair index bit)

def packRangeSequences (sequences : Fin 2 → ℕ → ℕ → ℕ) (side : Fin 2) (index : ℕ) : ℕ :=
  sequences side (Nat.unpair index).1 (Nat.unpair index).2

@[simp] theorem unpackRangeSequence_pack (sequences : Fin 2 → ℕ → ℕ → ℕ) (side : Fin 2) :
    unpackRangeSequence (packRangeSequences sequences) side = sequences side := by
  funext index bit
  simp only [unpackRangeSequence, packRangeSequences, Nat.unpair_pair]

private def rangeInclusionSentence (left right : Fin 2) : Formula (Fin 2) 0 :=
  .all (.ex (.all (.equal
    (read left (binary Nat.pair Primrec₂.natPair (level 0) (level 2)))
    (read right (binary Nat.pair Primrec₂.natPair (level 1) (level 2))))))

private theorem holds_rangeInclusionSentence (code : Fin 2 → ℕ → ℕ) (left right : Fin 2) :
    Holds code (rangeInclusionSentence left right) Fin.elim0 ↔
      Set.range (unpackRangeSequence code left) ⊆ Set.range (unpackRangeSequence code right) := by
  have hFormula : Holds code (rangeInclusionSentence left right) Fin.elim0 ↔
      ∀ i : ℕ, ∃ j : ℕ, ∀ k : ℕ,
        unpackRangeSequence code left i k = unpackRangeSequence code right j k := by
    simp only [rangeInclusionSentence, holds_all, holds_ex, holds_equal, eval_read, eval_binary,
      eval_level, unpackRangeSequence] <;> rfl
  refine hFormula.trans ⟨?_, ?_⟩
  · intro h a ha
    obtain ⟨i, rfl⟩ := ha
    obtain ⟨j, hj⟩ := h i
    exact ⟨j, (funext hj).symm⟩
  · intro h i
    obtain ⟨j, hj⟩ := h (show unpackRangeSequence code left i ∈
      Set.range (unpackRangeSequence code left) from ⟨i, rfl⟩)
    exact ⟨j, fun k => congrFun hj.symm k⟩

/-- The arithmetic sentence expressing equality of the ranges of two packed sequences. -/
@[no_expose] def countableRangeEqualityCode : Formula (Fin 2) 0 :=
  rangeInclusionSentence 0 1 ⊓ rangeInclusionSentence 1 0

theorem holds_countableRangeEqualityCode (code : Fin 2 → ℕ → ℕ) :
    Holds code countableRangeEqualityCode Fin.elim0 ↔
      Set.range (unpackRangeSequence code 0) = Set.range (unpackRangeSequence code 1) := by
  simp only [countableRangeEqualityCode, holds_inf, holds_rangeInclusionSentence,
    Set.Subset.antisymm_iff]

/-- Every pair of sequences of Baire reals has the stated code evaluation. -/
theorem holds_countableRangeEqualityCode_pack (sequences : Fin 2 → ℕ → ℕ → ℕ) :
    Holds (packRangeSequences sequences) countableRangeEqualityCode Fin.elim0 ↔
      Set.range (sequences 0) = Set.range (sequences 1) := by
  simp only [holds_countableRangeEqualityCode, unpackRangeSequence_pack]

/-- The arithmetic range-equivalence code defines a Borel set of the two packed reals. -/
theorem measurableSet_countableRangeEqualityCode :
    MeasurableSet {code : Fin 2 → ℕ → ℕ |
      Set.range (unpackRangeSequence code 0) = Set.range (unpackRangeSequence code 1)} := by
  simpa only [holds_countableRangeEqualityCode] using
    measurableSet_arithmeticHolds countableRangeEqualityCode Fin.elim0

end Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode.Arithmetic
