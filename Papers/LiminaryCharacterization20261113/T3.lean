module

public import Papers.LiminaryCharacterization20261113.T8
public import Papers.LiminaryCharacterization20261113.T9

/-! # The introductory ordinal realization theorem -/

public section

namespace Papers.LiminaryCharacterization20261113

-- @node: thm:intro-realization
/-- [Every positive countable ordinal is a Pedersen rank of a separable preliminary AF algebra; the
positive countable Fell ranks of separable type I algebras are exactly ωα + 1 for countable α and ωλ
for positive countable limit λ, each realized by a nonzero separable preliminary AF algebra with
countable Hausdorff spectrum; and every countable α has such a unital realization with compact
spectrum, Pedersen length α + 1, and both Pedersen and Fell rank ωα + 1](goal). -/
theorem intro_realization :
    (∀ η : Ordinal.{1}, 0 < η → η < omegaOne →
      ∃ B : BundledCStar.{0}, Separability B.1 ∧ IsPreliminary B.1 ∧ IsAF B.1 ∧
        pedersenRank B.1 = η) ∧
    {η : Ordinal.{1} | ∃ B : BundledCStar.{0}, Separability B.1 ∧
      ∃ hB : IsTypeI B.1, 0 < η ∧ η < omegaOne ∧
        fellRank hB = (η : WithTop Ordinal)} = fellOrdinalForms ∧
    (∀ η ∈ fellOrdinalForms, ∃ B : BundledCStar.{0}, ∃ hg : GoodRealization B.1,
      fellRank hg.2.2.1.1 = (η : WithTop Ordinal)) ∧
    (∀ α < omegaOne, ∃ B : BundledUnitalCStar, ∃ hg : GoodUnitalRealization B,
      pedersenLength B.1 = α + 1 ∧ pedersenRank B.1 = omegaMul α + 1 ∧
      fellRank hg.1.2.2.1.1 = ((omegaMul α + 1 : Ordinal) : WithTop Ordinal)) := by
  obtain ⟨β, hβ⟩ := exists_cofinalChoice
  obtain ⟨hpedersen, _, _⟩ := all_pedersen_ranks β hβ
  obtain ⟨hforms, hfell⟩ := all_fell_ranks
  refine ⟨?_, hforms, hfell, ?_⟩
  · intro η hpos hcount
    obtain ⟨B, hg, hrank⟩ := hpedersen η hpos hcount
    exact ⟨B, hg.2.1, hg.2.2.1, hg.2.2.2.1, hrank⟩
  · intro α hα
    obtain ⟨hg, hlen, hrank, hfell, _⟩ :=
      successor_realization β hβ α hα
    exact ⟨realizationAlgebra β hβ α, hg, hlen, hrank, hfell⟩

end Papers.LiminaryCharacterization20261113
