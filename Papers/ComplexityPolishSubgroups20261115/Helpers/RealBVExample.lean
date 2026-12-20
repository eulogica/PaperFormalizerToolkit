module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceInteriorInsertionVariationRowLower
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceFrechetTerminalRows
public import Papers.ComplexityPolishSubgroups20261115.Foundations.CosetSigmaTwoCriterion
public import Papers.ComplexityPolishSubgroups20261115.Foundations.PolishRange

@[expose] public section

noncomputable section

namespace Papers.ComplexityPolishSubgroups20261115.RealBVExample

open Set Filter Topology TopologicalSpace BorelHierarchy SequenceGroups CosetComplexity
open scoped ENNReal

local instance : CompleteSpace (Multiplicative ℝ) := inferInstanceAs (CompleteSpace ℝ)
local instance : PolishSpace (Multiplicative ℝ) := inferInstanceAs (PolishSpace ℝ)

/-- The literal variation-norm model of the vanishing real sequences of finite variation. -/
def bv0Polish : PolishSubgroup (ℕ → Multiplicative ℝ) :=
  PolishSubgroup.ofContinuousInjectiveHom (bvRowHom (Multiplicative ℝ))
    (continuous_pi (continuous_bvRowHom_coordinate (Multiplicative ℝ))) (bvRowHom_injective _)

theorem bv0Polish_carrier :
    (bv0Polish.subgroup : Set (ℕ → Multiplicative ℝ)) =
      (CofinalSystem.finiteVariationRows (normGroupNorm (Multiplicative ℝ)) : Set (ℕ → Multiplicative ℝ)) :=
  bvRowHom_range _

theorem mem_bv0Polish_iff (x : ℕ → ℝ) :
    x ∈ bv0Polish.subgroup ↔ Tendsto x atTop (𝓝 0) ∧ Summable (fun n ↦ |x n - x (n + 1)|) := by
  change x ∈ (bv0Polish.subgroup : Set (ℕ → Multiplicative ℝ)) ↔ _
  rw [bv0Polish_carrier]
  change (Tendsto x atTop (𝓝 0) ∧ (∑' n : ℕ, ENNReal.ofReal ‖-x (n + 1) + x n‖) < ⊤) ↔ _
  simp only [neg_add_eq_sub, Real.norm_eq_abs, and_congr_right_iff]
  intro _
  exact ⟨fun h ↦ by
    simpa only [ENNReal.toReal_ofReal (abs_nonneg _)] using ENNReal.summable_toReal h.ne,
    fun h ↦ h.tsum_ofReal_lt_top⟩

/-- The real linear tail-sum map is onto the literal subgroup. -/
theorem range_variationTail_real : range (variationRowLinear ℝ) =
    (bv0Polish.subgroup : Set (ℕ → Multiplicative ℝ)) := by
  rw [bv0Polish_carrier]
  exact range_variationRowLinear ℝ

/-- The exact variation norm of a tail-sum row is the ℓ₁ norm of its increments. -/
theorem variationTail_real_norm (a : LinearL1Rows ℝ) :
    ‖a‖ = ∑' n : ℕ, |variationRowLinear ℝ a n - variationRowLinear ℝ a (n + 1)| := by
  have h (n : ℕ) : variationRowLinear ℝ a n - variationRowLinear ℝ a (n + 1) = a n := by
    have hInc := congrFun (l1Tail_increment (Multiplicative ℝ) a) n
    change -(variationRowLinear ℝ a (n + 1)) + variationRowLinear ℝ a n = a n at hInc
    simpa only [sub_eq_add_neg, add_comm] using hInc
  simp only [h]
  exact l1_norm_eq_tsum (Multiplicative ℝ) a

/-- Example 3.6, in the actual real sequence group with its product topology. -/
theorem example_bv : IsDifferencePi (ℕ → Multiplicative ℝ) 2 (bv0Polish.subgroup : Set _) ∧
    ¬ PotentialComplexity.Sigma 2 (relation bv0Polish.subgroup) := by
  have hND : ¬ DiscreteTopology (Multiplicative ℝ) := by
    intro h
    exact not_isOpen_singleton (0 : ℝ) (@isOpen_discrete ℝ _ h _)
  obtain ⟨hD, hNot⟩ := finiteVariationRows_exact_difference_pi_two hND
  refine ⟨bv0Polish_carrier ▸ hD, ?_⟩
  intro h
  exact hNot (bv0Polish_carrier ▸ (potentialSigma_two_iff_isSigma_two bv0Polish.subgroup
    bv0Polish.borel_carrier).1 h)

end Papers.ComplexityPolishSubgroups20261115.RealBVExample
