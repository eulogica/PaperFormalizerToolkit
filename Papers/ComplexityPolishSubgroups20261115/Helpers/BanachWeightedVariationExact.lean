module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachWeightedVariationOperator
public import Papers.ComplexityPolishSubgroups20261115.Helpers.ExactUpperFractionalIndex
public import Papers.ComplexityPolishSubgroups20261115.Helpers.LimitDifferenceSuccessorModels
public import Papers.ComplexityPolishSubgroups20261115.Foundations.DifferenceLemma
public import Papers.ComplexityPolishSubgroups20261115.Helpers.AdditiveRangeHilbertBaseBidual
public import Papers.ComplexityPolishSubgroups20261115.Helpers.Pointclasses
public import Papers.ComplexityPolishSubgroups20261115.TLimLemBall
public import Mathlib.Topology.Order.LiminfLimsup

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.BanachRealizations

open Set Filter Topology TopologicalSpace BidualImages SequenceGroups BorelHierarchy
open LimitDifference FractionalOrdinal
open scoped ENNReal BigOperators Ordinal

noncomputable section

local instance variationHilbertFact : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

theorem weightedVariationOperator_single_apply (m n : ℕ) (t : ℝ) :
    weightedVariationOperator (lp.single 1 m t) n =
      if n ≤ m then nuclearCoordinateWeight n * t else 0 := by
  classical
  rw [weightedVariationOperator_apply]
  by_cases h : n ≤ m
  · rw [if_pos h, tsum_eq_single (m - n)]
    · rw [Nat.sub_add_cancel h, lp.single_apply_self]
    · intro k hk
      exact lp.single_apply_ne _ _ _ (by omega)
  · rw [if_neg h]
    have hz (k : ℕ) : lp.single (E := fun _ : ℕ ↦ ℝ) 1 m t (k + n) = 0 :=
      lp.single_apply_ne _ _ _ (by omega)
    simp only [hz, tsum_zero, mul_zero]

private theorem single_mem_range_weightedVariationOperator (n : ℕ) (t : ℝ) :
    lp.single (E := fun _ : ℕ ↦ ℝ) 2 n t ∈ range weightedVariationOperator := by
  classical
  let s := t / nuclearCoordinateWeight n
  cases n with
  | zero =>
    refine ⟨lp.single 1 0 s, ?_⟩
    ext i
    rw [weightedVariationOperator_single_apply]
    by_cases hi : i = 0
    · subst i
      rw [if_pos le_rfl, lp.single_apply_self]
      exact mul_div_cancel₀ _ (nuclearCoordinateWeight_pos 0).ne'
    · rw [if_neg (by omega), lp.single_apply_ne _ _ _ hi]
  | succ n =>
    refine ⟨lp.single 1 (n + 1) s - lp.single 1 n s, ?_⟩
    ext i
    rw [map_sub]
    change weightedVariationOperator (lp.single 1 (n + 1) s) i -
      weightedVariationOperator (lp.single 1 n s) i =
        lp.single (E := fun _ : ℕ ↦ ℝ) 2 (n + 1) t i
    rw [weightedVariationOperator_single_apply, weightedVariationOperator_single_apply]
    by_cases hi : i = n + 1
    · subst i
      rw [if_pos le_rfl, if_neg (by omega), sub_zero, lp.single_apply_self]
      exact mul_div_cancel₀ _ (nuclearCoordinateWeight_pos _).ne'
    · rw [lp.single_apply_ne _ _ _ hi]
      by_cases hk : i ≤ n
      · simp only [if_pos hk, if_pos (show i ≤ n + 1 by omega), sub_self]
      · simp only [if_neg hk, if_neg (show ¬ i ≤ n + 1 by omega), sub_self]

theorem weightedVariationOperator_denseRange : DenseRange weightedVariationOperator := by
  classical
  intro y
  refine mem_closure_of_tendsto (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) y) ?_
  apply Eventually.of_forall
  intro s
  change (∑ n ∈ s, lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (y n)) ∈
    weightedVariationOperator.toLinearMap.range
  exact Submodule.sum_mem _ fun n _ ↦ single_mem_range_weightedVariationOperator n (y n)

/-- The Hilbert vector with every unweighted coordinate equal to one. -/
noncomputable def constantWeightedVariationRow : RealSequenceHilbert := by
  refine ⟨nuclearCoordinateWeight, memℓp_gen ?_⟩
  have h : Summable (fun n : ℕ ↦ (((1 : ℝ) / 2) ^ 2) ^ (n + 1)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective Nat.succ_injective
  convert h using 1
  ext n
  change ‖nuclearCoordinateWeight n‖ ^ (2 : ℝ≥0∞).toReal =
    (((1 : ℝ) / 2) ^ 2) ^ (n + 1)
  rw [Real.norm_of_nonneg (nuclearCoordinateWeight_pos n).le, ENNReal.toReal_ofNat]
  change nuclearCoordinateWeight n ^ ((2 : ℕ) : ℝ) = _
  rw [Real.rpow_natCast, nuclearCoordinateWeight, ← pow_mul, ← pow_mul, Nat.mul_comm (n + 1) 2]

theorem constantWeightedVariationRow_apply (n : ℕ) :
    constantWeightedVariationRow n = nuclearCoordinateWeight n := rfl

theorem constantWeightedVariationRow_not_mem_range :
    constantWeightedVariationRow ∉ range weightedVariationOperator := by
  intro h
  have hc := (mem_range_weightedVariationOperator_iff _).mp h |>.1
  have hOne : unweightVariation constantWeightedVariationRow = fun _ ↦ 1 := by
    funext n
    rw [unweightVariation, constantWeightedVariationRow_apply,
      div_self (nuclearCoordinateWeight_pos n).ne']
  rw [hOne] at hc
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hc)

/-- The literal test with the lower limit of the absolute values is equivalent
to convergence to zero for a row of finite total variation. -/
theorem mem_range_weightedVariationOperator_iff_liminf (y : RealSequenceHilbert) :
    y ∈ range weightedVariationOperator ↔
      Summable (fun n ↦ ‖unweightVariation y n - unweightVariation y (n + 1)‖) ∧
        liminf (fun n ↦ |unweightVariation y n|) atTop = 0 := by
  rw [mem_range_weightedVariationOperator_iff]
  constructor
  · rintro ⟨hZero, hVariation⟩
    refine ⟨hVariation, ?_⟩
    have h : Tendsto (fun n ↦ |unweightVariation y n|) atTop (𝓝 |(0 : ℝ)|) :=
      (continuous_abs.tendsto (0 : ℝ)).comp hZero
    simpa only [abs_zero] using h.liminf_eq
  · rintro ⟨hVariation, hLim⟩
    refine ⟨?_, hVariation⟩
    have hFin : CofinalSystem.incrementHom (G := Multiplicative ℝ) (unweightVariation y) ∈
        CofinalSystem.finiteLengthRows (normGroupNorm (Multiplicative ℝ)) := by
      change (∑' n, ENNReal.ofReal ‖-unweightVariation y (n + 1) + unweightVariation y n‖) < ⊤
      simpa only [sub_eq_add_neg, add_comm (unweightVariation y _)] using
        hVariation.tsum_ofReal_lt_top
    obtain ⟨a, ha⟩ := exists_limit_of_finite_increment_length (G := Multiplicative ℝ)
      (unweightVariation y) hFin
    have ha' : Tendsto (unweightVariation y) atTop (𝓝 (Multiplicative.toAdd a)) := ha
    have hTendsto : Tendsto (fun n ↦ |unweightVariation y n|) atTop
        (𝓝 |Multiplicative.toAdd a|) :=
      (continuous_abs.tendsto (Multiplicative.toAdd a)).comp ha'
    have hAbs := hTendsto.liminf_eq
    rw [hLim] at hAbs
    rwa [abs_eq_zero.mp hAbs.symm] at ha'

theorem tendsto_weightedVariationOperator_single_one :
    Tendsto (fun m : ℕ ↦ weightedVariationOperator (lp.single 1 m (1 : ℝ))) atTop
      (𝓝 constantWeightedVariationRow) := by
  classical
  let F (m : ℕ) : RealSequenceHilbert :=
    ∑ i ∈ Finset.range (m + 1), lp.single (E := fun _ : ℕ ↦ ℝ) 2 i (nuclearCoordinateWeight i)
  have hEq (m : ℕ) : F m = weightedVariationOperator (lp.single 1 m (1 : ℝ)) := by
    ext n
    change (∑ i ∈ Finset.range (m + 1), lp.single (E := fun _ : ℕ ↦ ℝ) 2 i
      (nuclearCoordinateWeight i)) n = _
    change nuclearCoordinateEval n (∑ i ∈ Finset.range (m + 1), lp.single 2 i
      (nuclearCoordinateWeight i)) = _
    rw [map_sum, weightedVariationOperator_single_apply]
    by_cases hn : n ≤ m
    · rw [if_pos hn, mul_one, Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr (by omega))]
      · change lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (nuclearCoordinateWeight n) n = _
        rw [lp.single_apply_self]
      · intro i hi hin
        change lp.single (E := fun _ : ℕ ↦ ℝ) 2 i (nuclearCoordinateWeight i) n = 0
        exact lp.single_apply_ne _ _ _ hin.symm
    · rw [if_neg hn]
      apply Finset.sum_eq_zero
      intro i hi
      change lp.single (E := fun _ : ℕ ↦ ℝ) 2 i (nuclearCoordinateWeight i) n = 0
      exact lp.single_apply_ne _ _ _ (by have := Finset.mem_range.mp hi; omega)
  have hSum := (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
    constantWeightedVariationRow).tendsto_sum_nat
  exact ((hSum.comp (tendsto_add_atTop_nat 1)).congr hEq)

theorem weightedVariationOperator_range_not_sigma :
    ¬ IsSigma RealSequenceHilbert 2 (range weightedVariationOperator) := by
  intro h
  apply constantWeightedVariationRow_not_mem_range
  apply (lim_lem_ball weightedVariationOperator).mp h
  apply mem_closure_of_tendsto tendsto_weightedVariationOperator_single_one
  apply Eventually.of_forall
  intro n
  refine ⟨lp.single 1 n (1 : ℝ), ?_, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 1),
    norm_one]

theorem weightedVariationOperator_range_not_pi :
    ¬ IsPi RealSequenceHilbert 2 (range weightedVariationOperator) := by
  intro h
  let : BaireSpace (Multiplicative RealSequenceHilbert) :=
    inferInstanceAs (BaireSpace RealSequenceHilbert)
  let H : Subgroup (Multiplicative RealSequenceHilbert) :=
    weightedVariationOperator.toLinearMap.range.toAddSubgroup.toSubgroup
  have hH : IsGδ (H : Set (Multiplicative RealSequenceHilbert)) :=
    BorelHierarchy.isGδ_of_isPi_two h
  have hDense : Dense (H : Set (Multiplicative RealSequenceHilbert)) :=
    weightedVariationOperator_denseRange
  have hTop := subgroup_eq_top_of_dense_isGδ H hH hDense
  exact constantWeightedVariationRow_not_mem_range
    (show (Multiplicative.ofAdd constantWeightedVariationRow) ∈ H from hTop ▸ Subgroup.mem_top _)

local instance variationHilbertSep : SeparableSpace RealSequenceHilbert :=
  realSequenceHilbert_separable
local instance variationHilbertPolish : PolishSpace (Multiplicative RealSequenceHilbert) :=
  inferInstanceAs (PolishSpace RealSequenceHilbert)
local instance variationDomainSep : SeparableSpace VariationDomain :=
  inferInstanceAs (SeparableSpace (L1Rows (Multiplicative ℝ)))

theorem weightedVariationOperator_range_exact_difference :
    IsDifferencePi RealSequenceHilbert 2 (range weightedVariationOperator) ∧
      ¬ IsDifferencePi RealSequenceHilbert 2 (range weightedVariationOperator)ᶜ := by
  refine ⟨weightedVariationOperator_range_difference, ?_⟩
  let H := operatorPolishRange weightedVariationOperator weightedVariationOperator_injective
  intro hDual
  let a := CountableOrdinal.one.succ
  have ha : a.val = 2 := one_add_one_eq_two
  have hDual' : IsDifferencePi (Multiplicative RealSequenceHilbert) a.val
      (H.subgroup : Set _)ᶜ := by
    rw [ha]
    exact hDual
  have hc := H.dualDifference_collapse a (by rw [ha]; norm_num) hDual'
  rw [ha] at hc
  exact hc.elim weightedVariationOperator_range_not_pi weightedVariationOperator_range_not_sigma

local instance variationHilbertMeasurable : MeasurableSpace RealSequenceHilbert :=
  borel RealSequenceHilbert
local instance variationHilbertBorel : BorelSpace RealSequenceHilbert := ⟨rfl⟩
local instance variationHilbertMultiplicativeMeasurable :
    MeasurableSpace (Multiplicative RealSequenceHilbert) := borel _
local instance variationHilbertMultiplicativeBorel :
    BorelSpace (Multiplicative RealSequenceHilbert) := ⟨rfl⟩

/-- The base difference class is the upper fractional index at zero. -/
theorem weightedVariationOperator_range_index :
    ∃ hBorel : MeasurableSet (range weightedVariationOperator),
      borelIndex RealSequenceHilbert (range weightedVariationOperator) hBorel =
        upper CountableOrdinal.zero := by
  let H := operatorPolishRange weightedVariationOperator weightedVariationOperator_injective
  have hBorel : MeasurableSet (range weightedVariationOperator) := H.borel_carrier
  refine ⟨hBorel, ?_⟩
  have hNo : ¬ ∃ b : Ordinal.{0}, CountableOrdinal.zero.val = b + 1 := by
    rintro ⟨b, hb⟩
    exact (ne_of_gt (add_pos_of_right (zero_lt_one' Ordinal) b)) hb.symm
  have hRank : successorRank CountableOrdinal.zero.val = 2 := by
    simp only [successorRank, CountableOrdinal.zero, add_zero, one_add_one_eq_two]
  refine borelIndex_eq_upper_of_exact_nonsuccessor_difference hBorel _ hNo ?_ ?_
  · rw [hRank]
    exact weightedVariationOperator_range_exact_difference.1
  · rw [hRank]
    exact weightedVariationOperator_range_exact_difference.2

end

end Papers.ComplexityPolishSubgroups20261115.BanachRealizations
