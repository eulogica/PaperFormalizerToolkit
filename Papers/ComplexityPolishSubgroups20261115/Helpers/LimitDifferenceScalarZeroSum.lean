module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.LimitDifference

open Set
open scoped ENNReal

noncomputable section

abbrev ScalarL1 : Type := ↥(lp (fun _ : ℕ ↦ ℝ) 1)

theorem memℓp_one_iff_summable_norm {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)]
    {x : ∀ n, E n} : Memℓp x 1 ↔ Summable (fun n ↦ ‖x n‖) := by
  simpa only [ENNReal.toReal_one, Real.rpow_one] using
    (memℓp_gen_iff (E := E) (f := x) (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal))

theorem lpOne_norm_eq_tsum_norm {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)]
    (x : lp E 1) : ‖x‖ = ∑' n, ‖x n‖ := by
  simpa only [ENNReal.toReal_one, Real.rpow_one] using
    (lp.hasSum_norm (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal) x).tsum_eq.symm

/-- The sum of a summable scalar sequence, as a bounded linear functional. -/
abbrev scalarL1Sum : StrongDual ℝ ScalarL1 := lp.tsumCLM (α := ℕ) (𝕜 := ℝ) (E := ℝ)

abbrev ScalarZeroSum := scalarL1Sum.ker

def scalarL1Tail (x : ScalarL1) : ScalarL1 :=
  ⟨fun n ↦ x (n + 1),
    memℓp_one_iff_summable_norm.mpr
      ((summable_nat_add_iff 1).mpr (memℓp_one_iff_summable_norm.mp x.property))⟩

def scalarL1Prepend (a : ℝ) (x : ScalarL1) : ScalarL1 :=
  ⟨(fun | 0 => a | n + 1 => x n),
    memℓp_one_iff_summable_norm.mpr
      ((summable_nat_add_iff 1).mp (memℓp_one_iff_summable_norm.mp x.property))⟩

private theorem scalarL1Sum_decomp (x : ScalarL1) :
    scalarL1Sum x = x 0 + scalarL1Sum (scalarL1Tail x) :=
  x.property.summable_of_one.tsum_eq_zero_add

private theorem scalarL1_prepend_sum (a : ℝ) (x : ScalarL1) :
    scalarL1Sum (scalarL1Prepend a x) = a + scalarL1Sum x := by
  rw [scalarL1Sum_decomp]
  rfl

private theorem scalarL1_norm_decomp (x : ScalarL1) :
    ‖x‖ = ‖x 0‖ + ‖scalarL1Tail x‖ := by
  rw [lpOne_norm_eq_tsum_norm, lpOne_norm_eq_tsum_norm (scalarL1Tail x)]
  exact (memℓp_one_iff_summable_norm.mp x.property).tsum_eq_zero_add

private theorem scalarL1_prepend_norm (a : ℝ) (x : ScalarL1) :
    ‖scalarL1Prepend a x‖ = ‖a‖ + ‖x‖ := by
  rw [scalarL1_norm_decomp]
  rfl

def scalarZeroSumLinearEquiv : ScalarL1 ≃ₗ[ℝ] ScalarZeroSum where
  toFun x := ⟨scalarL1Prepend (-scalarL1Sum x) x, by
    change scalarL1Sum (scalarL1Prepend (-scalarL1Sum x) x) = 0
    rw [scalarL1_prepend_sum, neg_add_cancel]⟩
  invFun x := scalarL1Tail x.val
  left_inv _ := rfl
  right_inv x := by
    apply Subtype.ext
    apply lp.ext
    funext n
    cases n with
    | zero =>
      change -scalarL1Sum (scalarL1Tail x.val) = x.val 0
      have h : scalarL1Sum x.val = 0 := x.property
      rw [scalarL1Sum_decomp] at h
      linarith
    | succ n => rfl
  map_add' x y := by
    apply Subtype.ext
    apply lp.ext
    funext n
    cases n with
    | zero =>
      change -scalarL1Sum (x + y) = -scalarL1Sum x + -scalarL1Sum y
      rw [map_add, neg_add]
    | succ n => rfl
  map_smul' r x := by
    apply Subtype.ext
    apply lp.ext
    funext n
    cases n with
    | zero =>
      change -scalarL1Sum (r • x) = r • (-scalarL1Sum x)
      simp only [map_smul, smul_neg]
    | succ n => rfl

/-- The scalar zero-sum hyperplane is linearly homeomorphic to real ℓ₁.
The map prepends the negative sum and its inverse drops coordinate zero. -/
def scalarZeroSumEquiv : ScalarL1 ≃L[ℝ] ScalarZeroSum :=
  scalarZeroSumLinearEquiv.toContinuousLinearEquivOfBounds 2 1
    (fun x ↦ by
      change ‖scalarL1Prepend (-scalarL1Sum x) x‖ ≤ 2 * ‖x‖
      rw [scalarL1_prepend_norm, norm_neg]
      have h : ‖scalarL1Sum x‖ ≤ ‖x‖ := lp.norm_tsum_le x
      linarith)
    (fun x ↦ by
      change ‖scalarL1Tail x.val‖ ≤ 1 * ‖x.val‖
      rw [one_mul, scalarL1_norm_decomp x.val]
      exact le_add_of_nonneg_left (norm_nonneg _))

theorem scalarZeroSumEquiv_apply_zero (x : ScalarL1) :
    (scalarZeroSumEquiv x).val 0 = -(∑' n, x n) := rfl

theorem scalarZeroSumEquiv_apply_succ (x : ScalarL1) (n : ℕ) :
    (scalarZeroSumEquiv x).val (n + 1) = x n := rfl

end

end Papers.ComplexityPolishSubgroups20261115.LimitDifference
