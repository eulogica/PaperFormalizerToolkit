module

public import Papers.LiminaryCharacterization20261113.T8
public import Papers.LiminaryCharacterization20261113.T9
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-! # The introductory ordinal realization theorem -/

public section

namespace Papers.LiminaryCharacterization20261113

open Set Ordinal Filter Order

-- @node: exists_countable_predecessor_sequence
/-- If [α is positive](hyp:hpos) and [has at most countable cardinality](hyp:hcount),
then [there is a nondecreasing sequence of ordinals strictly below α whose successors
have supremum α](goal). -/
lemma exists_countable_predecessor_sequence (α : Ordinal.{1})
    (hpos : 0 < α) (hcount : α.card ≤ Cardinal.aleph0) :
    ∃ b : ℕ → Ordinal.{1}, Monotone b ∧ (∀ n, b n < α) ∧
      (⨆ n, b n + 1) = α := by
  have hmk : Cardinal.mk (Iio α) ≤ Cardinal.aleph0 := by
    rw [Cardinal.mk_Iio_ordinal]
    simpa only [Cardinal.lift_aleph0] using (Cardinal.lift_le.mpr hcount)
  let : Countable (Iio α) := Cardinal.mk_le_aleph0_iff.mp hmk
  let : Nonempty (Iio α) := ⟨⟨0, hpos⟩⟩
  obtain ⟨f, hmono, hcof⟩ := exists_seq_monotone_tendsto_atTop_atTop (Iio α)
  refine ⟨fun n ↦ (f n).1, fun _ _ h ↦ hmono h, fun n ↦ (f n).2, ?_⟩
  apply le_antisymm
  · exact Ordinal.iSup_le fun n ↦ add_one_le_of_lt (f n).2
  · apply le_of_forall_lt
    intro γ hγ
    obtain ⟨n, hn⟩ := eventually_atTop.mp ((tendsto_atTop.mp hcof) ⟨γ, hγ⟩)
    have hγn : γ ≤ (f n).1 := hn n le_rfl
    exact (lt_add_one γ).trans_le
      ((add_le_add hγn le_rfl).trans (Ordinal.le_iSup (fun n ↦ (f n).1 + 1) n))

-- @node: exists_cofinalChoice
/-- [One can simultaneously choose, for every positive countable ordinal, a nondecreasing
sequence of smaller ordinals whose successors have that ordinal as their supremum](goal). -/
lemma exists_cofinalChoice : ∃ β : Ordinal.{1} → ℕ → Ordinal.{1}, CofinalChoice β := by
  classical
  have hstage (α : Ordinal.{1}) : ∃ b : ℕ → Ordinal.{1},
      0 < α → α < omegaOne →
        Monotone b ∧ (∀ n, b n < α) ∧ (⨆ n, b n + 1) = α := by
    by_cases hp : 0 < α
    · by_cases hc : α < omegaOne
      · have hcard : α.card ≤ Cardinal.aleph0 := by
          exact Cardinal.lt_aleph_one_iff.mp (Cardinal.lt_ord.mp hc)
        obtain ⟨b, hb⟩ := exists_countable_predecessor_sequence α hp hcard
        exact ⟨b, fun _ _ ↦ hb⟩
      · exact ⟨fun _ ↦ 0, fun _ h ↦ (hc h).elim⟩
    · exact ⟨fun _ ↦ 0, fun h _ ↦ (hp h).elim⟩
  choose β hβ using hstage
  exact ⟨β, hβ⟩

-- @node: thm:intro-realization
/-- Assuming [the Archbold–Somerset trace estimate](hyp:h_trace_of_gate),
[Fell homogeneous local triviality](hyp:h_homogeneous_of_gate), and [the Hida–Koszmider
scatteredness criterion for every admissible choice of cofinal sequences](hyp:h_scattered_of_gate),
[every positive countable ordinal is a Pedersen rank of a separable preliminary AF algebra;
the positive countable Fell ranks of separable type I algebras are exactly ωα + 1 for countable
α and ωλ for positive countable limit λ, each realized by a nonzero separable preliminary AF
algebra with countable Hausdorff spectrum; and every countable α has such a unital realization
with compact spectrum, Pedersen length α + 1, and both Pedersen and Fell rank ωα + 1](goal). -/
theorem intro_realization
    (h_trace_of_gate : ArchboldSomersetTraceEstimate.{0, 1})
    (h_homogeneous_of_gate : FellHomogeneousLocalTriviality.{0})
    (h_scattered_of_gate : ∀ (β : Ordinal.{1} → ℕ → Ordinal.{1}) (hβ : CofinalChoice β),
      HidaKoszmiderScatteredCriterion β hβ) :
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
  have hscattered := h_scattered_of_gate β hβ
  obtain ⟨hpedersen, _, _⟩ := all_pedersen_ranks β hβ h_trace_of_gate hscattered
  obtain ⟨hforms, hfell⟩ := all_fell_ranks β hβ h_trace_of_gate
    h_homogeneous_of_gate hscattered
  refine ⟨?_, hforms, hfell, ?_⟩
  · intro η hpos hcount
    obtain ⟨B, hg, hrank⟩ := hpedersen η hpos hcount
    exact ⟨B, hg.2.1, hg.2.2.1, hg.2.2.2.1, hrank⟩
  · intro α hα
    obtain ⟨hg, hlen, hrank, hfell, _⟩ :=
      successor_realization β hβ h_trace_of_gate hscattered α hα
    exact ⟨realizationAlgebra β hβ α, hg, hlen, hrank, hfell⟩

end Papers.LiminaryCharacterization20261113
