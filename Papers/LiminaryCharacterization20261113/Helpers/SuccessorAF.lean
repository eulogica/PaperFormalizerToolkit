module

public import Papers.LiminaryCharacterization20261113.Helpers.SuccessorBase
public import Papers.LiminaryCharacterization20261113.Helpers.AFMatrix
public import Papers.LiminaryCharacterization20261113.Helpers.AFC0Sum

/-! # AF preservation throughout the recursive realization family

Unfold a positive stage and apply matrix, direct-sum, and unitization preservation
to the smaller stages supplied by the cofinal choice.
-/

public section

namespace Papers.LiminaryCharacterization20261113

open Helpers

/-- Given [a cofinal choice of earlier stages](hyp:hβ), at [a positive ordinal](hyp:hpos)
that [is countable](hyp:hα), [the pointed realization is the unitization of the
vanishing direct sum of two-by-two matrix algebras over the chosen earlier realizations,
with its scalar quotient character](goal). -/
-- @node: pointedRealization_positive
lemma pointedRealization_positive (β : Ordinal.{1} → ℕ → Ordinal.{1})
    (hβ : CofinalChoice β) {α : Ordinal.{1}} (hpos : 0 < α) (hα : α < omegaOne) :
    pointedRealization β hβ α =
      ⟨⟨Unitization ℂ (c0Sum (fun n ↦
        (matrixUnitalAlgebra (realizationAlgebra β hβ (β α n)) 2).1)), inferInstance⟩,
        scalarQuotientCharacter _⟩ := by
  unfold pointedRealization
  rw [WellFounded.fix_eq]
  simp only [hpos, hα, ↓reduceDIte]
  rfl

/-- Given [a cofinal choice of earlier stages](hyp:hβ), [the realization algebra at
every countable ordinal is approximately finite-dimensional](goal). -/
-- @node: realizationAlgebra_isAF
lemma realizationAlgebra_isAF (β : Ordinal.{1} → ℕ → Ordinal.{1})
    (hβ : CofinalChoice β) :
    ∀ α < omegaOne, IsAF (realizationAlgebra β hβ α).1 := by
  intro α
  induction α using Ordinal.induction with
  | h α ih =>
    intro hα
    by_cases hz : α = 0
    · subst α
      change IsAF (pointedRealization β hβ 0).1.1
      rw [pointedRealization_zero β hβ]
      exact scalar_isAF
    · have hpos : 0 < α := bot_lt_iff_ne_bot.mpr hz
      change IsAF (pointedRealization β hβ α).1.1
      rw [pointedRealization_positive β hβ hpos hα]
      apply unitization_isAF
      apply c0Sum_isAF
      intro n
      exact matrixAlgebra_isAF
        (ih (β α n) ((hβ α hpos hα).2.1 n)
          (lt_trans ((hβ α hpos hα).2.1 n) hα)) 2

end Papers.LiminaryCharacterization20261113
