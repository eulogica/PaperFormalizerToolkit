module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.FractionalOrdinal

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.CountableOrdinal

open Order
open scoped Ordinal Cardinal

/-- Every countable ordinal is a finite tail above zero or a positive limit. -/
theorem exists_limitBase_add_nat (a : CountableOrdinal) :
    ∃ (b : CountableOrdinal) (n : ℕ), (b.val = 0 ∨ IsSuccLimit b.val) ∧ a.val = b.val + n := by
  refine (@Ordinal.limitRecOn
    (fun o : Ordinal.{0} ↦ ∀ _ : o < ω₁,
      ∃ (b : CountableOrdinal) (n : ℕ), (b.val = 0 ∨ IsSuccLimit b.val) ∧ o = b.val + n)
    a.val ?_ ?_ ?_) a.property
  · intro h
    exact ⟨⟨0, h⟩, 0, Or.inl rfl, by simp⟩
  · intro o ih h
    obtain ⟨b, n, hb, ho⟩ := ih ((lt_add_one o).trans h)
    refine ⟨b, n + 1, hb, ?_⟩
    simp only [Nat.cast_add, Nat.cast_one, ← add_assoc, ← ho]
  · intro o ho _ h
    exact ⟨⟨o, h⟩, 0, Or.inr ho, by simp⟩

end Papers.ComplexityPolishSubgroups20261115.CountableOrdinal
