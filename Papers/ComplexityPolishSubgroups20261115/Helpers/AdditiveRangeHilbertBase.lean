module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.GeometricNuclearOperator
public import Papers.ComplexityPolishSubgroups20261115.Helpers.CosetOrbitPointclasses

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.BidualImages

open Set Function BorelHierarchy
open scoped BigOperators ENNReal

/-- The diagonal used for the level-two range example. Natural-number index `n`
represents the manuscript's positive coordinate `n + 1`. -/
noncomputable def additiveRangeHilbertDiagonal : RealSequenceHilbert →L[ℝ] RealSequenceHilbert :=
  geometricNuclearOperator nuclearCoordinateEval

private theorem norm_nuclearCoordinateEval_le_one (n : ℕ) : ‖nuclearCoordinateEval n‖ ≤ 1 := by
  apply (nuclearCoordinateEval n).opNorm_le_bound zero_le_one
  intro x
  change ‖x n‖ ≤ 1 * ‖x‖
  rw [one_mul]
  exact lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) x n

theorem additiveRangeHilbertDiagonal_apply (x : RealSequenceHilbert) (n : ℕ) :
    additiveRangeHilbertDiagonal x n = nuclearCoordinateWeight n * x n := by
  exact DFunLike.congr_fun
    (nuclearCoordinateEval_comp_geometricNuclearOperator _ norm_nuclearCoordinateEval_le_one n) x

theorem additiveRangeHilbertDiagonal_apply_inv_pow (x : RealSequenceHilbert) (n : ℕ) :
    additiveRangeHilbertDiagonal x n = ((2 : ℝ) ^ (n + 1))⁻¹ * x n := by
  rw [additiveRangeHilbertDiagonal_apply, nuclearCoordinateWeight, one_div, inv_pow]

theorem additiveRangeHilbertDiagonal_compact : IsCompactOperator additiveRangeHilbertDiagonal :=
  geometricNuclearOperator_isCompactOperator _ norm_nuclearCoordinateEval_le_one

theorem additiveRangeHilbertDiagonal_injective : Injective additiveRangeHilbertDiagonal := by
  intro x y h
  ext n
  have hn := congrArg (fun z : RealSequenceHilbert ↦ z n) h
  simp only [additiveRangeHilbertDiagonal_apply] at hn
  exact mul_left_cancel₀ (nuclearCoordinateWeight_pos n).ne' hn

private theorem hilbertExponent_pos : 0 < (2 : ℝ≥0∞).toReal := by norm_num

/-- The actual image of the ball is defined by the finite square-norm tests on the
coordinatewise preimage. The converse constructs that preimage in `lp`. -/
theorem additiveRangeHilbertDiagonal_image_closedBall_zero {r : ℝ} (hr : 0 ≤ r) :
    additiveRangeHilbertDiagonal '' Metric.closedBall 0 r =
      ⋂ s : Finset ℕ, {y : RealSequenceHilbert |
        ∑ n ∈ s, ‖y n / nuclearCoordinateWeight n‖ ^ (2 : ℝ≥0∞).toReal ≤
          r ^ (2 : ℝ≥0∞).toReal} := by
  classical
  ext y
  simp only [mem_iInter, mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩ s
    have hxnorm : ‖x‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
    have hcoordinate (n : ℕ) :
        additiveRangeHilbertDiagonal x n / nuclearCoordinateWeight n = x n := by
      rw [additiveRangeHilbertDiagonal_apply, mul_comm, mul_div_cancel_right₀ _
        (nuclearCoordinateWeight_pos n).ne']
    simp_rw [hcoordinate]
    exact (lp.sum_rpow_le_norm_rpow hilbertExponent_pos x s).trans
      (Real.rpow_le_rpow (norm_nonneg _) hxnorm hilbertExponent_pos.le)
  · intro hy
    let f : ℕ → ℝ := fun n ↦ y n / nuclearCoordinateWeight n
    let x : RealSequenceHilbert := ⟨f, memℓp_gen' hy⟩
    refine ⟨x, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact lp.norm_le_of_forall_sum_le hilbertExponent_pos hr hy
    · ext n
      rw [additiveRangeHilbertDiagonal_apply]
      change nuclearCoordinateWeight n * (y n / nuclearCoordinateWeight n) = y n
      rw [mul_comm, div_mul_cancel₀ _ (nuclearCoordinateWeight_pos n).ne']

private theorem additiveRangeHilbertDiagonal_isClosed_image_closedBall_zero (r : ℝ) :
    IsClosed (additiveRangeHilbertDiagonal '' Metric.closedBall 0 r) := by
  by_cases hr : 0 ≤ r
  · rw [additiveRangeHilbertDiagonal_image_closedBall_zero hr]
    apply isClosed_iInter
    intro s
    apply isClosed_le (continuous_finsetSum _ fun n _ ↦ ?_) continuous_const
    exact (((nuclearCoordinateEval n).continuous.div_const _).norm.rpow_const
      fun _ ↦ Or.inr hilbertExponent_pos.le)
  · have hEmpty : Metric.closedBall (0 : RealSequenceHilbert) r = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hr (dist_nonneg.trans (Metric.mem_closedBall.mp hx))
    rw [hEmpty, image_empty]
    exact isClosed_empty

/-- The image of every closed ball is compact in the original Hilbert norm. -/
theorem additiveRangeHilbertDiagonal_compact_image_closedBall (a : RealSequenceHilbert) (r : ℝ) :
    IsCompact (additiveRangeHilbertDiagonal '' Metric.closedBall a r) := by
  have hZero : IsCompact (additiveRangeHilbertDiagonal '' Metric.closedBall 0 r) := by
    have h := additiveRangeHilbertDiagonal_compact.isCompact_closure_image_closedBall r
    change IsCompact (closure (additiveRangeHilbertDiagonal '' Metric.closedBall 0 r)) at h
    rwa [(additiveRangeHilbertDiagonal_isClosed_image_closedBall_zero r).closure_eq] at h
  have hTranslate : additiveRangeHilbertDiagonal '' Metric.closedBall a r =
      (fun y ↦ additiveRangeHilbertDiagonal a + y) ''
        (additiveRangeHilbertDiagonal '' Metric.closedBall 0 r) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨additiveRangeHilbertDiagonal (x - a), ⟨x - a, ?_, rfl⟩, ?_⟩
      · simpa only [Metric.mem_closedBall, dist_eq_norm, sub_zero] using hx
      · change additiveRangeHilbertDiagonal a + additiveRangeHilbertDiagonal (x - a) =
          additiveRangeHilbertDiagonal x
        rw [← map_add, add_comm a, sub_add_cancel]
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨a + x, ?_, map_add _ _ _⟩
      simpa only [Metric.mem_closedBall, dist_eq_norm, sub_zero, add_sub_cancel_left] using hx
  rw [hTranslate]
  exact hZero.image (continuous_const.add continuous_id)

private theorem single_mem_range_additiveRangeHilbertDiagonal (n : ℕ) (t : ℝ) :
    lp.single (E := fun _ : ℕ ↦ ℝ) 2 n t ∈ range additiveRangeHilbertDiagonal := by
  classical
  refine ⟨lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (t / nuclearCoordinateWeight n), ?_⟩
  ext i
  rw [additiveRangeHilbertDiagonal_apply]
  by_cases hi : i = n
  · subst i
    rw [lp.single_apply_self, lp.single_apply_self, mul_comm,
      div_mul_cancel₀ _ (nuclearCoordinateWeight_pos n).ne']
  · rw [lp.single_apply_ne _ _ _ hi, lp.single_apply_ne _ _ _ hi, mul_zero]

theorem additiveRangeHilbertDiagonal_denseRange : DenseRange additiveRangeHilbertDiagonal := by
  classical
  intro y
  refine mem_closure_of_tendsto (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) y) ?_
  apply Filter.Eventually.of_forall
  intro s
  change (∑ n ∈ s, lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (y n)) ∈
    additiveRangeHilbertDiagonal.toLinearMap.range
  exact Submodule.sum_mem _ fun n _ ↦ single_mem_range_additiveRangeHilbertDiagonal n (y n)

/-- The weight vector has no preimage, since its only possible inverse coordinates
are all one. -/
theorem exists_not_mem_range_additiveRangeHilbertDiagonal :
    ∃ y : RealSequenceHilbert, y ∉ range additiveRangeHilbertDiagonal := by
  have hWeight : Memℓp nuclearCoordinateWeight (2 : ℝ≥0∞) := by
    apply memℓp_gen
    have h : Summable (fun n : ℕ ↦ (((1 : ℝ) / 2) ^ 2) ^ (n + 1)) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective Nat.succ_injective
    convert h using 1
    ext n
    change ‖nuclearCoordinateWeight n‖ ^ (2 : ℝ≥0∞).toReal =
      (((1 : ℝ) / 2) ^ 2) ^ (n + 1)
    rw [Real.norm_of_nonneg (nuclearCoordinateWeight_pos n).le, ENNReal.toReal_ofNat]
    change nuclearCoordinateWeight n ^ ((2 : ℕ) : ℝ) = _
    rw [Real.rpow_natCast, nuclearCoordinateWeight, ← pow_mul, ← pow_mul, Nat.mul_comm (n + 1) 2]
  refine ⟨⟨nuclearCoordinateWeight, hWeight⟩, ?_⟩
  rintro ⟨x, hx⟩
  have hCoordinates (n : ℕ) : x n = 1 := by
    have h := congrArg (fun y : RealSequenceHilbert ↦ y n) hx
    change additiveRangeHilbertDiagonal x n = nuclearCoordinateWeight n at h
    rw [additiveRangeHilbertDiagonal_apply] at h
    exact mul_left_cancel₀ (nuclearCoordinateWeight_pos n).ne' (h.trans (mul_one _).symm)
  have hSum : Summable (fun _ : ℕ ↦ (1 : ℝ)) := by
    simpa only [hCoordinates, norm_one, Real.one_rpow] using
      (lp.memℓp x).summable hilbertExponent_pos
  let : Finite ℕ := Finite.of_summable_const zero_lt_one hSum
  exact not_finite ℕ

theorem additiveRangeHilbertDiagonal_range_exact_sigma_two :
    IsSigma RealSequenceHilbert 2 (range additiveRangeHilbertDiagonal) ∧
      ¬ IsPi RealSequenceHilbert 2 (range additiveRangeHilbertDiagonal) := by
  constructor
  · refine isSigma_two_iff_exists_closed.mpr
      ⟨fun n : ℕ ↦ additiveRangeHilbertDiagonal '' Metric.closedBall 0 n,
        fun n ↦ (additiveRangeHilbertDiagonal_compact_image_closedBall 0 n).isClosed, ?_⟩
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨n, hn⟩ := exists_nat_ge ‖x‖
      exact mem_iUnion.mpr ⟨n, ⟨x, by simpa only [Metric.mem_closedBall, dist_zero_right] using hn,
        rfl⟩⟩
    · intro hy
      obtain ⟨_, x, _, rfl⟩ := mem_iUnion.mp hy
      exact mem_range_self x
  · intro hPi
    let : BaireSpace (Multiplicative RealSequenceHilbert) :=
      inferInstanceAs (BaireSpace RealSequenceHilbert)
    let H : Subgroup (Multiplicative RealSequenceHilbert) :=
      additiveRangeHilbertDiagonal.toLinearMap.range.toAddSubgroup.toSubgroup
    have hH : IsGδ (H : Set (Multiplicative RealSequenceHilbert)) :=
      CosetComplexity.isGδ_of_isPi_two hPi
    have hd : Dense (H : Set (Multiplicative RealSequenceHilbert)) :=
      additiveRangeHilbertDiagonal_denseRange
    have hTop := subgroup_eq_top_of_dense_isGδ H hH hd
    obtain ⟨y, hy⟩ := exists_not_mem_range_additiveRangeHilbertDiagonal
    apply hy
    change Multiplicative.ofAdd y ∈ H
    rw [hTop]
    trivial

end Papers.ComplexityPolishSubgroups20261115.BidualImages
