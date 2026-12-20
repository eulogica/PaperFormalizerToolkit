module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.GeometricNuclearOperator
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceFrechetTerminalRows
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceInteriorInsertionVariationRowUpper

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.BanachRealizations

open Set Filter Topology BidualImages SequenceGroups BorelHierarchy
open scoped ENNReal BigOperators

abbrev VariationDomain := LinearL1Rows ℝ

/-- The unweighted tail-sum functional on the real increment space. -/
noncomputable def variationTailFunctional (n : ℕ) : StrongDual ℝ VariationDomain :=
  (ContinuousLinearMap.proj n).comp (variationRowLinear ℝ)

theorem variationTailFunctional_apply (n : ℕ) (a : VariationDomain) :
    variationTailFunctional n a = ∑' k : ℕ, a (k + n) := rfl

theorem norm_variationTailFunctional_le_one (n : ℕ) : ‖variationTailFunctional n‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro a
  rw [one_mul]
  exact l1Tail_norm_le (Multiplicative ℝ) a n

/-- The actual compact map `a ↦ (2⁻ⁿ ∑_{k≥n} aₖ)ₙ`, with Lean index zero
corresponding to the manuscript's index one. -/
noncomputable def weightedVariationOperator : VariationDomain →L[ℝ] RealSequenceHilbert :=
  geometricNuclearOperator variationTailFunctional

theorem weightedVariationOperator_apply (a : VariationDomain) (n : ℕ) :
    weightedVariationOperator a n = nuclearCoordinateWeight n * (∑' k : ℕ, a (k + n)) := by
  exact DFunLike.congr_fun
    (nuclearCoordinateEval_comp_geometricNuclearOperator variationTailFunctional
      norm_variationTailFunctional_le_one n) a

theorem weightedVariationOperator_compact : IsCompactOperator weightedVariationOperator :=
  geometricNuclearOperator_isCompactOperator variationTailFunctional norm_variationTailFunctional_le_one

theorem weightedVariationOperator_injective : Function.Injective weightedVariationOperator := by
  intro x y h
  apply variationRowLinear_injective ℝ
  funext n
  have hn := congrArg (fun z : RealSequenceHilbert ↦ z n) h
  simp only [weightedVariationOperator_apply] at hn
  exact mul_left_cancel₀ (nuclearCoordinateWeight_pos n).ne' hn

/-- Remove exactly the geometric factor from each coordinate. -/
noncomputable def unweightVariation (y : RealSequenceHilbert) (n : ℕ) : ℝ :=
  y n / nuclearCoordinateWeight n

theorem continuous_unweightVariation : Continuous unweightVariation := by
  apply continuous_pi
  intro n
  exact (nuclearCoordinateEval n).continuous.div_const _

theorem unweightVariation_operator (a : VariationDomain) :
    unweightVariation (weightedVariationOperator a) = variationRowLinear ℝ a := by
  funext n
  change weightedVariationOperator a n / nuclearCoordinateWeight n = _
  rw [weightedVariationOperator_apply, mul_comm, mul_div_cancel_right₀ _
    (nuclearCoordinateWeight_pos n).ne']
  rfl

theorem weightedVariationOperator_range :
    range weightedVariationOperator =
      unweightVariation ⁻¹'
        (CofinalSystem.finiteVariationRows (normGroupNorm (Multiplicative ℝ)) :
          Set (ℕ → Multiplicative ℝ)) := by
  rw [← range_variationRowLinear ℝ]
  ext y
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, (unweightVariation_operator a).symm⟩
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    ext n
    have h := congrFun ha n
    change (∑' k : ℕ, a (k + n)) = y n / nuclearCoordinateWeight n at h
    rw [weightedVariationOperator_apply, h, mul_comm,
      div_mul_cancel₀ _ (nuclearCoordinateWeight_pos n).ne']

/-- The weighted range is exactly the vanishing real rows whose successive
differences are absolutely summable, after removing the weights. -/
theorem mem_range_weightedVariationOperator_iff (y : RealSequenceHilbert) :
    y ∈ range weightedVariationOperator ↔
      Tendsto (unweightVariation y) atTop (𝓝 0) ∧
        Summable (fun n ↦ ‖unweightVariation y n - unweightVariation y (n + 1)‖) := by
  rw [weightedVariationOperator_range]
  change (Tendsto (unweightVariation y) atTop (𝓝 0) ∧
    (∑' n, ENNReal.ofReal ‖-unweightVariation y (n + 1) + unweightVariation y n‖) < ⊤) ↔ _
  simp only [add_comm (-unweightVariation y _), ← sub_eq_add_neg]
  apply and_congr_right
  intro _
  constructor
  · intro h
    simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using ENNReal.summable_toReal h.ne
  · exact Summable.tsum_ofReal_lt_top

theorem weightedVariationOperator_range_difference :
    IsDifferencePi RealSequenceHilbert 2 (range weightedVariationOperator) := by
  rw [weightedVariationOperator_range]
  exact (isDifferencePi_two_finiteVariationRows (G := Multiplicative ℝ)).preimage
    continuous_unweightVariation

end Papers.ComplexityPolishSubgroups20261115.BanachRealizations
