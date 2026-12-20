module

public import Papers.LiminaryCharacterization20261113.Helpers.PedersenRealizationRanks

/-! # Realization of all nonzero countable Pedersen ranks and lengths -/

public section

namespace Papers.LiminaryCharacterization20261113

-- @env: S3
variable (β : Ordinal.{1} → ℕ → Ordinal.{1}) (hβ : CofinalChoice β)

-- @node: thm:all-pedersen
/-- Given nondecreasing sequences of smaller ordinals with cofinal successor heights
at every positive countable stage, [the Archbold–Somerset trace estimate](hyp:h_trace_of_gate),
and [the Hida–Koszmider scatteredness criterion for the recursive family](hyp:h_scattered_of_gate),
[every positive countable ordinal occurs as a Pedersen rank, every positive countable
successor occurs as a unital Pedersen length, and every positive countable limit η occurs
as the Pedersen length of a c₀ sum of recursive algebras at countable stages below η whose
successors have supremum η; all these algebras are nonzero, separable, preliminary, and AF
with countable Hausdorff spectrum, and the unital realizations have compact spectrum](goal). -/
theorem all_pedersen_ranks
    (h_trace_of_gate : ArchboldSomersetTraceEstimate.{0, 1})
    (h_scattered_of_gate : HidaKoszmiderScatteredCriterion β hβ) :
    (∀ η : Ordinal.{1}, 0 < η → η < omegaOne →
      ∃ B : BundledCStar.{0}, GoodRealization B.1 ∧ pedersenRank B.1 = η) ∧
    (∀ η ∈ nonzeroCountableSuccessors, ∃ B : BundledUnitalCStar,
      GoodUnitalRealization B ∧ pedersenLength B.1 = η) ∧
    (∀ η : Ordinal.{1}, 0 < η → η < omegaOne → Order.IsSuccLimit η →
      ∃ a : ℕ → Ordinal.{1}, (∀ n, a n < η ∧ a n < omegaOne) ∧
        (⨆ n, a n + 1) = η ∧
        GoodRealization (c0Sum (fun n ↦ (realizationAlgebra β hβ (a n)).1)) ∧
        pedersenLength (c0Sum (fun n ↦ (realizationAlgebra β hβ (a n)).1)) = η) := by
  refine ⟨?_, ?_, ?_⟩
  · exact countable_pedersen_rank_realization β hβ h_trace_of_gate h_scattered_of_gate
  · exact successor_pedersen_length_realization β hβ h_trace_of_gate h_scattered_of_gate
  · exact limit_pedersen_length_realization β hβ h_trace_of_gate h_scattered_of_gate

end Papers.LiminaryCharacterization20261113
