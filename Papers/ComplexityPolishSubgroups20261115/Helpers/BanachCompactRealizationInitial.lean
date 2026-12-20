module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachCompactRealizationAssembly
public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachConvergentSequenceRealization

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.BanachRealizations

open TopologicalSpace BorelHierarchy FractionalOrdinal BidualImages
open BanachConvergentSequenceRealization
open scoped Ordinal

local instance initialConvergentSep : SeparableSpace ConvergentSequences :=
  separableSpace_convergentSequences
local instance initialConvergentComplete : CompleteSpace ConvergentSequences :=
  completeSpace_convergentSequences
local instance initialHilbertSep : SeparableSpace RealSequenceHilbert := realSequenceHilbert_separable

/-- The initial multiplicative factor is the checked compact diagonal on
the actual Banach space of convergent sequences. -/
noncomputable def initialMultiplicativeCompactFactor :
    ExactMultiplicativeCompactFactor CountableOrdinal.one where
  Target := RealSequenceHilbert
  witness := ⟨ConvergentSequences, convergentSequenceDiagonal,
    convergentSequenceDiagonal_injective, convergentSequenceDiagonal_compact⟩
  pi := by simpa [CountableOrdinal.one, successorRank, show (1 + 1 + 1 : Ordinal.{0}) = 3 by norm_num]
    using convergentSequenceDiagonal_isPi_three
  not_sigma := by
    simpa [CountableOrdinal.one, successorRank, show (1 + 1 + 1 : Ordinal.{0}) = 3 by norm_num]
      using convergentSequenceDiagonal_not_isSigma_three

/-- The base factor is proved locally, so assembly requires only the
higher multiplicative factors, indexed by positive predecessors. -/
theorem nonempty_compactRealization_of_positiveMultiplicativeFactors
    (hFactor : ∀ b : CountableOrdinal, 0 < b.val → Nonempty (ExactMultiplicativeCompactFactor b.succ))
    (ξ : FractionalOrdinal) (hξ : IsBanachIndex ξ) : Nonempty (CompactRealization ξ) := by
  apply nonempty_compactRealization_of_multiplicativeFactors _ ξ hξ
  intro a ha
  obtain ⟨b, hb⟩ := ha
  let prev : CountableOrdinal := ⟨b, (lt_add_one b).trans (hb ▸ a.property)⟩
  have hEq : a = prev.succ := Subtype.ext hb
  by_cases hz : b = 0
  · have hOne : a = CountableOrdinal.one := Subtype.ext
      (by simpa only [CountableOrdinal.one, hz, zero_add] using hb)
    rw [hOne]
    exact ⟨initialMultiplicativeCompactFactor⟩
  · rw [hEq]
    exact hFactor prev (pos_iff_ne_zero.mpr hz)

end Papers.ComplexityPolishSubgroups20261115.BanachRealizations
