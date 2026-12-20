module

public import Papers.LiminaryCharacterization20261113.Helpers.MatrixCornerRepresentations
public import Papers.LiminaryCharacterization20261113.Helpers.SuccessorSpectrum

/-! # Preliminarity throughout the recursive realization family

The scalar base case and matrix-corner compression supply the inductive component
hypothesis for the proved unitized direct-sum representation classification.
-/

public section

namespace Papers.LiminaryCharacterization20261113

/-- Given [a cofinal choice of earlier stages](hyp:hβ), [the realization algebra at
every countable ordinal is type I and has only finite-dimensional irreducible
representations](goal). -/
-- @node: realizationAlgebra_isPreliminary
lemma realizationAlgebra_isPreliminary (β : Ordinal.{1} → ℕ → Ordinal.{1})
    (hβ : CofinalChoice β) :
    ∀ α < omegaOne, IsPreliminary (realizationAlgebra β hβ α).1 := by
  intro α
  induction α using Ordinal.induction with
  | h α ih =>
    intro hα
    by_cases hz : α = 0
    · subst α
      change IsPreliminary (pointedRealization β hβ 0).1.1
      rw [pointedRealization_zero β hβ]
      exact scalar_isPreliminary
    · have hpos : 0 < α := bot_lt_iff_ne_bot.mpr hz
      change IsPreliminary (pointedRealization β hβ α).1.1
      rw [pointedRealization_positive β hβ hpos hα]
      apply unitization_c0Sum_isPreliminary
      intro n
      exact matrixUnital_isPreliminary
        (ih (β α n) ((hβ α hpos hα).2.1 n)
          (lt_trans ((hβ α hpos hα).2.1 n) hα)) (by norm_num : 0 < 2)

end Papers.LiminaryCharacterization20261113
