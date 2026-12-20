module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceRealizationIndices
public import Papers.ComplexityPolishSubgroups20261115.Foundations.CumulativeMonotonicity

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.FractionalOrdinal

open Set Order
open scoped Ordinal

private theorem zero_or_limit_iff_not_successor (a : Ordinal.{0}) :
    (a = 0 ∨ IsSuccLimit a) ↔ ¬ ∃ b : Ordinal.{0}, a = b + 1 := by
  constructor
  · rintro (h0 | hL) ⟨b, hb⟩
    · have hPos : (0 : Ordinal.{0}) < b + 1 := (show 0 ≤ b from bot_le).trans_lt (lt_add_one b)
      rw [← hb, h0] at hPos
      exact (lt_irrefl _) hPos
    · have hStrict := hL.succ_lt (hb ▸ lt_add_one b)
      exact (lt_irrefl a) (by simpa only [succ_eq_add_one, ← hb] using hStrict)
  · induction a using Ordinal.limitRecOn with
    | zero => exact fun _ ↦ Or.inl rfl
    | add_one b _ => exact fun h ↦ (h ⟨b, rfl⟩).elim
    | limit a h _ => exact fun _ ↦ Or.inr h

/-- Besides the integer-power list in the Introduction, the allowed least
indices consist precisely of the successor-base lower half indices. -/
theorem isDeltaIndex_iff_realizationIndexZ_or_nextLower (ξ : FractionalOrdinal) :
    IsDeltaIndex ξ ↔ ξ ∈ realizationIndexZ ∨ ∃ a : CountableOrdinal, ξ = nextLower a := by
  constructor
  · intro h
    rcases fin4_eq_cases (tag ξ) with h0 | h1 | h2 | h3
    · exact Or.inl (Or.inl ⟨base ξ, Or.inl (eq_whole_of_tag_zero h0)⟩)
    · obtain ⟨b, hb⟩ := ξ.property h1
      let a : CountableOrdinal := ⟨b, ((lt_add_one b).trans_eq hb.symm).trans (base ξ).property⟩
      have ha : a.succ = base ξ := Subtype.ext hb.symm
      refine Or.inr ⟨a, ?_⟩
      rw [eq_lower_of_tag_one h1]
      apply Subtype.ext
      apply Prod.ext
      · exact ha.symm
      · rfl
    · exact Or.inl (Or.inl ⟨base ξ, Or.inr (eq_half_of_tag_two h2)⟩)
    · have hNo : ¬ ∃ b : Ordinal.{0}, (base ξ).val = b + 1 :=
        fun hs ↦ h ⟨h3, hs⟩
      exact Or.inl (Or.inr ⟨base ξ, (zero_or_limit_iff_not_successor _).2 hNo, eq_upper_of_tag_three h3⟩)
  · rintro (hZ | ⟨a, rfl⟩)
    · rcases hZ with ⟨a, rfl | rfl⟩ | ⟨a, ha, rfl⟩
      · simp [IsDeltaIndex]
      · simp [IsDeltaIndex]
      · exact fun h ↦ (zero_or_limit_iff_not_successor _).1 ha h.2
    · simp [IsDeltaIndex]

end Papers.ComplexityPolishSubgroups20261115.FractionalOrdinal
