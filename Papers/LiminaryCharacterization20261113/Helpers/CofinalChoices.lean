module

public import Papers.LiminaryCharacterization20261113.Helpers.RealizationCore
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-! # The ordinal sequences used in the recursive construction exist

At every positive countable ordinal there is a nondecreasing sequence of smaller ordinals whose
successors have that ordinal as their supremum, and such sequences can be chosen simultaneously.
-/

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

end Papers.LiminaryCharacterization20261113
