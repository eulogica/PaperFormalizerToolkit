module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, NormedSpace ℝ (E n)]

omit [∀ n, NormedSpace ℝ (E n)] in
private theorem hasSum_norm_lp_one (x : lp E 1) : HasSum (fun n ↦ ‖x n‖) ‖x‖ := by
  simpa only [ENNReal.toReal_one, Real.rpow_one] using
    lp.hasSum_norm (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal) x

private theorem summable_norm_coordinate_evaluations (f : ∀ n, StrongDual ℝ (E n))
    (hf : ∀ n, ‖f n‖ ≤ 1) (x : lp E 1) : Summable (fun n ↦ ‖f n (x n)‖) := by
  refine (hasSum_norm_lp_one x).summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  exact ((f n).le_opNorm (x n)).trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hf n) (norm_nonneg (x n)))

private theorem norm_tsum_coordinate_evaluations (f : ∀ n, StrongDual ℝ (E n))
    (hf : ∀ n, ‖f n‖ ≤ 1) (x : lp E 1) : ‖∑' n, f n (x n)‖ ≤ ‖x‖ := by
  have hNorm := summable_norm_coordinate_evaluations f hf x
  calc
    ‖∑' n, f n (x n)‖ ≤ ∑' n, ‖f n (x n)‖ := norm_tsum_le_tsum_norm hNorm
    _ ≤ ∑' n, ‖x n‖ := hNorm.tsum_le_tsum (fun n ↦ ((f n).le_opNorm (x n)).trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hf n) (norm_nonneg (x n))))
      (hasSum_norm_lp_one x).summable
    _ = ‖x‖ := (hasSum_norm_lp_one x).tsum_eq

/-- The absolutely convergent coordinate series as a linear map on the ℓ₁ sum. -/
noncomputable def limitHyperplaneSeriesLinear (f : ∀ n, StrongDual ℝ (E n))
    (hf : ∀ n, ‖f n‖ ≤ 1) : lp E 1 →ₗ[ℝ] ℝ where
  toFun x := ∑' n, f n (x n)
  map_add' x y := by
    simpa only [lp.coeFn_add, Pi.add_apply, map_add] using
      ((summable_norm_coordinate_evaluations f hf x).of_norm.tsum_add
        (summable_norm_coordinate_evaluations f hf y).of_norm)
  map_smul' c x := by
    simp only [lp.coeFn_smul, Pi.smul_apply, map_smul, RingHom.id_apply, smul_eq_mul, tsum_mul_left]

/-- The actual bounded linear functional on the ℓ₁ sum used to define the
limit-construction hyperplane. -/
noncomputable def limitHyperplaneSeriesFunctional (f : ∀ n, StrongDual ℝ (E n))
    (hf : ∀ n, ‖f n‖ ≤ 1) : StrongDual ℝ (lp E 1) :=
  (limitHyperplaneSeriesLinear f hf).mkContinuous 1 fun x ↦ by
    simpa only [limitHyperplaneSeriesLinear, LinearMap.coe_mk, AddHom.coe_mk, one_mul] using
      norm_tsum_coordinate_evaluations f hf x

@[simp]
theorem limitHyperplaneSeriesFunctional_apply (f : ∀ n, StrongDual ℝ (E n)) (hf : ∀ n, ‖f n‖ ≤ 1)
    (x : lp E 1) : limitHyperplaneSeriesFunctional f hf x = ∑' n, f n (x n) := rfl

theorem norm_limitHyperplaneSeriesFunctional_le (f : ∀ n, StrongDual ℝ (E n))
    (hf : ∀ n, ‖f n‖ ≤ 1) : ‖limitHyperplaneSeriesFunctional f hf‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  simpa only [limitHyperplaneSeriesFunctional_apply, one_mul] using norm_tsum_coordinate_evaluations f hf x

theorem limitHyperplaneSeriesFunctional_single (f : ∀ n, StrongDual ℝ (E n)) (hf : ∀ n, ‖f n‖ ≤ 1)
    (n : ℕ) (x : E n) : limitHyperplaneSeriesFunctional f hf (lp.single 1 n x) = f n x := by
  rw [limitHyperplaneSeriesFunctional_apply, tsum_eq_single n]
  · rw [lp.coeFn_single, Pi.single_eq_same]
  · intro k hk
    rw [lp.coeFn_single, Pi.single_eq_of_ne hk, map_zero]

/-- Hahn–Banach produces the norm-one coordinate functionals, and their
series is a norm-one functional taking value one on each chosen direction. -/
theorem exists_limitHyperplaneSeriesFunctional (u : ∀ n, E n) (hu : ∀ n, ‖u n‖ = 1) :
    ∃ (f : ∀ n, StrongDual ℝ (E n)) (hf : ∀ n, ‖f n‖ ≤ 1),
      (∀ n, ‖f n‖ = 1 ∧ f n (u n) = 1) ∧ ‖limitHyperplaneSeriesFunctional f hf‖ = 1 ∧
      ∀ n, limitHyperplaneSeriesFunctional f hf (lp.single 1 n (u n)) = 1 := by
  choose f hf hEval using fun n ↦ exists_dual_vector'' ℝ (u n)
  have hEvalOne (n : ℕ) : f n (u n) = 1 := (hEval n).trans (hu n)
  have hSeries (n : ℕ) : limitHyperplaneSeriesFunctional f hf (lp.single 1 n (u n)) = 1 :=
    (limitHyperplaneSeriesFunctional_single f hf n (u n)).trans (hEvalOne n)
  refine ⟨f, hf, fun n ↦ ⟨le_antisymm (hf n) ?_, hEvalOne n⟩,
    le_antisymm (norm_limitHyperplaneSeriesFunctional_le f hf) ?_, hSeries⟩
  · simpa only [hEvalOne n, hu n, norm_one, mul_one] using (f n).le_opNorm (u n)
  · have hUnit : ‖lp.single 1 0 (u 0)‖ = 1 := (lp.norm_single (by norm_num) 0 (u 0)).trans (hu 0)
    simpa only [hUnit, hSeries 0, norm_one, mul_one] using
      (limitHyperplaneSeriesFunctional f hf).le_opNorm (lp.single 1 0 (u 0))

end Papers.ComplexityPolishSubgroups20261115
