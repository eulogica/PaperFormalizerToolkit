module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachCompactRealizationCases

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.BanachRealizations

open Set Topology TopologicalSpace Order
open BorelHierarchy FractionalOrdinal BidualImages BanachCompactProduct
open scoped ZeroAtInfty Ordinal

attribute [local instance] CompactRangeOperator.instNormedAddCommGroup
  CompactRangeOperator.instNormedSpace CompactRangeOperator.instCompleteSpace
  CompactRangeOperator.instSeparableSpace
  AdditiveHilbertRangeWitness.instNormedAddCommGroup AdditiveHilbertRangeWitness.instNormedSpace
  AdditiveHilbertRangeWitness.instCompleteSpace

local instance assemblyHilbertSep : SeparableSpace RealSequenceHilbert := realSequenceHilbert_separable

/-- The compact multiplicative factor required in each successor row. The
operator and exact ambient pointclass are retained as mathematical data. -/
structure ExactMultiplicativeCompactFactor (a : CountableOrdinal) where
  Target : Type
  [instNormedAddCommGroup : NormedAddCommGroup Target]
  [instNormedSpace : NormedSpace ℝ Target]
  [instCompleteSpace : CompleteSpace Target]
  [instSeparableSpace : SeparableSpace Target]
  witness : CompactRangeOperator Target
  pi : IsPi Target (successorRank a.val) (range witness.operator)
  not_sigma : ¬ IsSigma Target (successorRank a.val) (range witness.operator)

attribute [local instance] ExactMultiplicativeCompactFactor.instNormedAddCommGroup
  ExactMultiplicativeCompactFactor.instNormedSpace ExactMultiplicativeCompactFactor.instCompleteSpace
  ExactMultiplicativeCompactFactor.instSeparableSpace

theorem nonempty_compactRealization_whole_of_compactFactor
    (a : CountableOrdinal) (ha : ∃ b : Ordinal.{0}, a.val = b + 1)
    (M : ExactMultiplicativeCompactFactor a) : Nonempty (CompactRealization (whole a)) := by
  let : MeasurableSpace M.Target := borel M.Target
  let : BorelSpace M.Target := ⟨rfl⟩
  have hBorel := IsPi.measurable M.Target M.pi
  have hRank : wholeRank a = successorRank a.val := if_pos ha
  have hIndex := borelIndex_eq_whole_of_exact_pi hBorel a
    (hRank.symm ▸ M.pi) (hRank.symm ▸ M.not_sigma)
  have hProper : range M.witness.operator ≠ univ := by
    intro h
    apply M.not_sigma
    rw [h]
    exact IsSigma.univ_of_pos (successorRank_pos a.val)
  exact ⟨⟨M.Target, M.witness, hProper, ⟨hBorel, hIndex⟩⟩⟩

theorem nonempty_compactRealization_half_of_compactFactor
    (a : CountableOrdinal) (ha : ∃ b : Ordinal.{0}, a.val = b + 1)
    (M : ExactMultiplicativeCompactFactor a) : Nonempty (CompactRealization (half a)) := by
  obtain ⟨W, hSep, hI, hC, hProper, hB, hIndex⟩ := exists_product_with_additive_factor a ha
    M.witness.operator M.witness.injective M.witness.compact M.pi M.not_sigma
  let : SeparableSpace W.Domain := hSep
  exact ⟨⟨RealSequenceHilbert × M.Target,
    ⟨W.Domain × M.witness.Domain, W.operator.prodMap M.witness.operator, hI, hC⟩,
    hProper, ⟨hB, hIndex⟩⟩⟩

/-- Assemble all rows once the compact multiplicative family has been
supplied for the successor bases. -/
theorem nonempty_compactRealization_of_multiplicativeFactors
    (hFactor : ∀ a : CountableOrdinal, (∃ b : Ordinal.{0}, a.val = b + 1) →
      Nonempty (ExactMultiplicativeCompactFactor a))
    (ξ : FractionalOrdinal) (hξ : IsBanachIndex ξ) : Nonempty (CompactRealization ξ) := by
  rcases (isBanachIndex_iff_cases ξ).mp hξ with rfl | ⟨limitBase, hLimit, hCases⟩
  · exact nonempty_compactRealization_closed
  rcases hCases with rfl | rfl | ⟨n, rfl | rfl | rfl⟩
  · exact nonempty_compactRealization_additive limitBase hLimit 0
  · exact nonempty_compactRealization_upper limitBase hLimit
  · let a := additiveRangePredecessor limitBase n
    obtain ⟨M⟩ := hFactor a.succ ⟨a.val, rfl⟩
    exact nonempty_compactRealization_whole_of_compactFactor a.succ ⟨a.val, rfl⟩ M
  · exact nonempty_compactRealization_additive limitBase hLimit (n + 1)
  · let a := additiveRangePredecessor limitBase n
    obtain ⟨M⟩ := hFactor a.succ ⟨a.val, rfl⟩
    exact nonempty_compactRealization_half_of_compactFactor a.succ ⟨a.val, rfl⟩ M

end Papers.ComplexityPolishSubgroups20261115.BanachRealizations
