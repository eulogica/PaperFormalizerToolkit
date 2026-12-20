module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.LimitDifference

open Set Filter Function
open scoped BigOperators ENNReal Topology

variable {E : ℕ → Type*} {Y : ℕ → Type*}
  [∀ n, NormedAddCommGroup (E n)] [∀ n, NormedSpace ℝ (E n)]
  [∀ n, NormedAddCommGroup (Y n)] [∀ n, NormedSpace ℝ (Y n)]

/-- Lean index `n` represents the positive index `n + 1` in the manuscript. -/
noncomputable def weight (n : ℕ) : ℝ := ((1 : ℝ) / 2) ^ (n + 1)

theorem weight_pos (n : ℕ) : 0 < weight n := by
  unfold weight
  positivity

private theorem hasSum_weight : HasSum weight 1 := by
  rw [show weight = (fun n ↦ ((1 : ℝ) / 2) ^ n * (1 / 2)) by
    funext n
    rw [weight, pow_succ]]
  simpa only [show (2 : ℝ) * (1 / 2) = 1 by norm_num] using
    hasSum_geometric_two.mul_right ((1 : ℝ) / 2)

/-- The coordinate operator with every other coordinate zero. -/
noncomputable def weightedBlock (R : ∀ n, E n →L[ℝ] Y n) (n : ℕ) : lp E 1 →L[ℝ] lp Y 2 :=
  weight n • (lp.singleContinuousLinearMap ℝ Y 2 n).comp
    ((R n).comp (lp.evalCLM ℝ E 1 n))

/-- The operator in `lim:eq:assembly`, on the actual ℓ₁ domain and ℓ₂ target. -/
noncomputable def weightedOperator (R : ∀ n, E n →L[ℝ] Y n) : lp E 1 →L[ℝ] lp Y 2 :=
  ∑' n, weightedBlock R n

theorem norm_weightedBlock_le (R : ∀ n, E n →L[ℝ] Y n) (hR : ∀ n, ‖R n‖ ≤ 1) (n : ℕ) :
    ‖weightedBlock R n‖ ≤ weight n := by
  apply (weightedBlock R n).opNorm_le_bound (weight_pos n).le
  intro x
  change ‖weight n • lp.single (E := Y) 2 n (R n (x n))‖ ≤ weight n * ‖x‖
  rw [norm_smul, Real.norm_of_nonneg (weight_pos n).le,
    lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
  apply mul_le_mul_of_nonneg_left _ (weight_pos n).le
  calc
    ‖R n (x n)‖ ≤ ‖R n‖ * ‖x n‖ := (R n).le_opNorm _
    _ ≤ ‖x n‖ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hR n) (norm_nonneg (x n))
    _ ≤ ‖x‖ := lp.norm_apply_le_norm one_ne_zero x n

theorem weightedOperator_norm_le_one (R : ∀ n, E n →L[ℝ] Y n) (hR : ∀ n, ‖R n‖ ≤ 1) :
    ‖weightedOperator R‖ ≤ 1 := by
  have hs := hasSum_weight.summable.of_nonneg_of_le (fun n ↦ norm_nonneg (weightedBlock R n))
    (norm_weightedBlock_le R hR)
  calc
    ‖weightedOperator R‖ ≤ ∑' n, ‖weightedBlock R n‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' n, weight n := hs.tsum_le_tsum (norm_weightedBlock_le R hR) hasSum_weight.summable
    _ = 1 := hasSum_weight.tsum_eq

variable [∀ n, CompleteSpace (Y n)]

theorem weightedBlock_summable (R : ∀ n, E n →L[ℝ] Y n) (hR : ∀ n, ‖R n‖ ≤ 1) :
    Summable (weightedBlock R) :=
  hasSum_weight.summable.of_norm_bounded (norm_weightedBlock_le R hR)

theorem weightedOperator_hasSum (R : ∀ n, E n →L[ℝ] Y n) (hR : ∀ n, ‖R n‖ ≤ 1) :
    HasSum (weightedBlock R) (weightedOperator R) :=
  (weightedBlock_summable R hR).hasSum

/-- The finite-coordinate truncations converge in the operator norm. -/
theorem tendsto_weightedOperator_truncation
    (R : ∀ n, E n →L[ℝ] Y n) (hR : ∀ n, ‖R n‖ ≤ 1) :
    Tendsto (fun k : ℕ ↦ ∑ n ∈ Finset.range k, weightedBlock R n) atTop
      (𝓝 (weightedOperator R)) :=
  (weightedOperator_hasSum R hR).tendsto_sum_nat

theorem weightedOperator_apply (R : ∀ n, E n →L[ℝ] Y n) (hR : ∀ n, ‖R n‖ ≤ 1)
    (x : lp E 1) (n : ℕ) : weightedOperator R x n = weight n • R n (x n) := by
  let A : (lp E 1 →L[ℝ] lp Y 2) →L[ℝ] Y n :=
    (lp.evalCLM ℝ Y 2 n).comp (ContinuousLinearMap.apply ℝ (lp Y 2) x)
  change A (weightedOperator R) = _
  rw [weightedOperator, A.map_tsum (weightedBlock_summable R hR), tsum_eq_single n]
  · change weight n • (lp.single (E := Y) 2 n (R n (x n))) n = _
    rw [lp.single_apply_self]
  · intro m hm
    change weight m • (lp.single (E := Y) 2 m (R m (x m))) n = 0
    rw [lp.single_apply_ne _ _ _ hm.symm, smul_zero]

theorem weightedOperator_single (R : ∀ n, E n →L[ℝ] Y n) (hR : ∀ n, ‖R n‖ ≤ 1)
    (n : ℕ) (x : E n) :
    weightedOperator R (lp.single 1 n x) = lp.single 2 n (weight n • R n x) := by
  ext m
  rw [weightedOperator_apply R hR]
  by_cases hm : m = n
  · subst m
    simp only [lp.single_apply_self]
  · rw [lp.single_apply_ne _ _ _ hm, lp.single_apply_ne _ _ _ hm, map_zero, smul_zero]

theorem weightedOperator_injective (R : ∀ n, E n →L[ℝ] Y n) (hR : ∀ n, ‖R n‖ ≤ 1)
    (hInj : ∀ n, Injective (R n)) : Injective (weightedOperator R) := by
  intro x y hxy
  ext n
  apply hInj n
  apply smul_right_injective (Y n) (weight_pos n).ne'
  have h := congrArg (fun z : lp Y 2 ↦ z n) hxy
  simpa only [weightedOperator_apply R hR] using h

omit [∀ n, CompleteSpace (Y n)] in
theorem isCompactOperator_weightedBlock (R : ∀ n, E n →L[ℝ] Y n)
    (hC : ∀ n, IsCompactOperator (R n)) (n : ℕ) : IsCompactOperator (weightedBlock R n) := by
  change IsCompactOperator (weight n • ((lp.singleContinuousLinearMap ℝ Y 2 n) ∘
    (R n ∘ lp.evalCLM ℝ E 1 n)))
  exact (((hC n).comp_clm (lp.evalCLM ℝ E 1 n)).clm_comp
    (lp.singleContinuousLinearMap ℝ Y 2 n)).smul _

theorem isCompactOperator_weightedOperator (R : ∀ n, E n →L[ℝ] Y n) (hR : ∀ n, ‖R n‖ ≤ 1)
    (hC : ∀ n, IsCompactOperator (R n)) : IsCompactOperator (weightedOperator R) := by
  apply isCompactOperator_of_tendsto (weightedOperator_hasSum R hR)
  apply Eventually.of_forall
  intro s
  change (∑ n ∈ s, weightedBlock R n) ∈ compactOperator (RingHom.id ℝ) (lp E 1) (lp Y 2)
  exact Submodule.sum_mem _ fun n _ ↦ isCompactOperator_weightedBlock R hC n

/-- Membership in the literal range means that the coordinate preimages can be
chosen in an ℓ₁-summable family. For injections those coordinates are unique. -/
theorem mem_range_weightedOperator_iff (R : ∀ n, E n →L[ℝ] Y n)
    (hR : ∀ n, ‖R n‖ ≤ 1) (y : lp Y 2) :
    y ∈ range (weightedOperator R) ↔
      ∃ x : ∀ n, E n, Summable (fun n ↦ ‖x n‖) ∧ ∀ n, y n = weight n • R n (x n) := by
  have hmem (x : ∀ n, E n) : Memℓp x 1 ↔ Summable (fun n ↦ ‖x n‖) := by
    simpa only [ENNReal.toReal_one, Real.rpow_one] using
      (memℓp_gen_iff (f := x) (by norm_num : 0 < (1 : ℝ≥0∞).toReal))
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x, (hmem x).mp (lp.memℓp x), weightedOperator_apply R hR x⟩
  · rintro ⟨x, hx, heq⟩
    let a : lp E 1 := ⟨x, (hmem x).mpr hx⟩
    refine ⟨a, ?_⟩
    ext n
    rw [weightedOperator_apply R hR, heq n]

/-- Recover the source coordinate from a point in the corresponding weighted block range. -/
noncomputable def recoveredCoordinate (R : ∀ n, E n →L[ℝ] Y n) (y : lp Y 2) (n : ℕ) : E n :=
  invFun (R n) ((weight n)⁻¹ • y n)

/-- For injective blocks the exact range condition tests the block ranges and
the ℓ₁-summability of the recovered coordinates. -/
theorem mem_range_weightedOperator_iff_recovered (R : ∀ n, E n →L[ℝ] Y n)
    (hR : ∀ n, ‖R n‖ ≤ 1) (hInj : ∀ n, Injective (R n)) (y : lp Y 2) :
    y ∈ range (weightedOperator R) ↔
      (∀ n, (weight n)⁻¹ • y n ∈ range (R n)) ∧
      Summable (fun n ↦ ‖recoveredCoordinate R y n‖) := by
  rw [mem_range_weightedOperator_iff R hR y]
  constructor
  · rintro ⟨x, hSum, hCoord⟩
    have hEq (n : ℕ) : (weight n)⁻¹ • y n = R n (x n) := by
      rw [hCoord n, smul_smul, inv_mul_cancel₀ (weight_pos n).ne', one_smul]
    refine ⟨fun n ↦ ⟨x n, (hEq n).symm⟩, ?_⟩
    have hRecover (n : ℕ) : recoveredCoordinate R y n = x n := by
      rw [recoveredCoordinate, hEq n]
      exact leftInverse_invFun (hInj n) (x n)
    simpa only [hRecover] using hSum
  · rintro ⟨hBlock, hSum⟩
    refine ⟨recoveredCoordinate R y, hSum, fun n ↦ ?_⟩
    have hx : R n (recoveredCoordinate R y n) = (weight n)⁻¹ • y n := invFun_eq (hBlock n)
    rw [hx, smul_smul, mul_inv_cancel₀ (weight_pos n).ne', one_smul]

private theorem single_mem_closure_weightedOperator_range (R : ∀ n, E n →L[ℝ] Y n)
    (hR : ∀ n, ‖R n‖ ≤ 1) (hDense : ∀ n, DenseRange (R n)) (n : ℕ) (y : Y n) :
    lp.single (E := Y) 2 n y ∈ closure (range (weightedOperator R)) := by
  let f : Y n → lp Y 2 := fun z ↦ lp.single 2 n (weight n • z)
  have hf : Continuous f := (lp.singleContinuousLinearMap ℝ Y 2 n).continuous.comp
    (continuous_const_smul _)
  have hy := mem_closure_image hf.continuousAt (hDense n ((weight n)⁻¹ • y))
  have hImage : f '' range (R n) ⊆ range (weightedOperator R) := by
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨lp.single 1 n x, weightedOperator_single R hR n x⟩
  have hy' := closure_mono hImage hy
  change lp.single 2 n (weight n • (weight n)⁻¹ • y) ∈ _ at hy'
  simpa only [smul_smul, mul_inv_cancel₀ (weight_pos n).ne', one_smul] using hy'

theorem denseRange_weightedOperator (R : ∀ n, E n →L[ℝ] Y n) (hR : ∀ n, ‖R n‖ ≤ 1)
    (hDense : ∀ n, DenseRange (R n)) : DenseRange (weightedOperator R) := by
  intro y
  change y ∈ closure (range (weightedOperator R))
  apply isClosed_closure.mem_of_tendsto (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) y)
  apply Eventually.of_forall
  intro s
  let L := (weightedOperator R).range.topologicalClosure
  have hL : (L : Set (lp Y 2)) = closure (range (weightedOperator R)) :=
    Submodule.topologicalClosure_coe _
  rw [← hL]
  apply L.sum_mem
  intro n _
  change lp.single 2 n (y n) ∈ (L : Set (lp Y 2))
  rw [hL]
  exact single_mem_closure_weightedOperator_range R hR hDense n (y n)

end Papers.ComplexityPolishSubgroups20261115.LimitDifference
