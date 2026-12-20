module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.FractionalOrdinal

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open scoped Ordinal

/-- The predecessor occurring in Theorem 12.1 when the positive finite
tail is written as `m + 1`. -/
def additiveRangePredecessor (limitBase : CountableOrdinal) (m : ℕ) : CountableOrdinal :=
  ⟨limitBase.val + (m : Ordinal), CountableOrdinal.add_lt_omega_one limitBase.property
    ((Ordinal.natCast_lt_omega0 m).trans Ordinal.omega0_lt_omega_one)⟩

@[simp]
theorem additiveRangePredecessor_zero (limitBase : CountableOrdinal) :
    additiveRangePredecessor limitBase 0 = limitBase := by
  apply Subtype.ext
  simp [additiveRangePredecessor]

theorem additiveRangePredecessor_add_one (limitBase : CountableOrdinal) (m : ℕ) :
    (additiveRangePredecessor limitBase m).val + 1 = limitBase.val + ((m + 1 : ℕ) : Ordinal) := by
  change limitBase.val + (m : Ordinal) + 1 = limitBase.val + ((m + 1 : ℕ) : Ordinal)
  rw [Nat.cast_add_one, add_assoc]

theorem additiveRangePredecessor_succ (limitBase : CountableOrdinal) (m : ℕ) :
    (additiveRangePredecessor limitBase m).succ = additiveRangePredecessor limitBase (m + 1) := by
  apply Subtype.ext
  exact additiveRangePredecessor_add_one limitBase m

theorem not_successor_of_zero_or_limit (limitBase : CountableOrdinal)
    (hLimit : limitBase.val = 0 ∨ Order.IsSuccLimit limitBase.val) : ¬ ∃ b : Ordinal, limitBase.val = b + 1 := by
  rintro ⟨b, hb⟩
  rcases hLimit with hZero | hLim
  · have hlt := Order.lt_succ b
    rw [Order.succ_eq_add_one, ← hb, hZero] at hlt
    exact (not_lt_of_ge bot_le) hlt
  · exact hLim.succ_ne b ((Order.succ_eq_add_one b).trans hb.symm)

end Papers.ComplexityPolishSubgroups20261115
