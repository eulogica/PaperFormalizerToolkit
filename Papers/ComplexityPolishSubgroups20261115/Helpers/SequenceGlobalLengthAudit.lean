module

public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Data.Real.Basic

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open scoped ENNReal

/-- The constant-one real row has infinite sum in the absolute-value length. -/
theorem real_constant_row_extended_sum_top :
    (∑' _ : ℕ, ENNReal.ofReal |(1 : ℝ)|) = ⊤ := by
  simpa only [abs_one, ENNReal.ofReal_one] using
    (ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) (c := 1) one_ne_zero)

/-- The row of successive integers has infinite supremum in the same length. -/
theorem real_natural_row_extended_sup_top :
    (⨆ n : ℕ, ENNReal.ofReal |(n : ℝ)|) = ⊤ := by
  have point (n : ℕ) : ENNReal.ofReal |(n : ℝ)| = n := by
    rw [abs_of_nonneg (show (0 : ℝ) ≤ n from Nat.cast_nonneg n), ENNReal.ofReal_natCast]
  simpa only [point] using ENNReal.iSup_natCast

end Papers.ComplexityPolishSubgroups20261115
