module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachTreePrintedPathWeights
public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachC0CubeTrace
public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachC0Target

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.BanachTree

open Set Filter Topology
open scoped ZeroAtInfty

noncomputable section

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- With Lean index `i` corresponding to positive child number `i + 1`, this puts the
scaled cube coordinates on the even-numbered children and zero on the odd ones. -/
def printedCubeValue (z : Z) (a : RealSequenceCube) (i : ℕ) : Z :=
  if i % 2 = 1 then ((a (i / 2) : ℝ) / weight i) • z else 0

theorem norm_printedCubeValue_le (z : Z) (hz : ‖z‖ = 1) (a : RealSequenceCube) (i : ℕ) :
    ‖printedCubeValue z a i‖ ≤ 1 / weight i := by
  unfold printedCubeValue
  split_ifs
  · rw [norm_smul, hz, mul_one, Real.norm_eq_abs, abs_div, abs_of_pos (weight_pos i)]
    exact div_le_div_of_nonneg_right (abs_le.mpr (a (i / 2)).property) (weight_pos i).le
  · rw [norm_zero]
    exact div_nonneg zero_le_one (weight_pos i).le

theorem printedCubeValue_tendsto (z : Z) (hz : ‖z‖ = 1) (a : RealSequenceCube) :
    Tendsto (printedCubeValue z a) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hWeight : Tendsto (fun i : ℕ ↦ 1 / weight i) atTop (𝓝 0) := by
    simpa [weight] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hWeight ε hε
  refine ⟨N, fun i hi ↦ ?_⟩
  rw [dist_zero_right]
  exact (norm_printedCubeValue_le z hz a i).trans_lt (by
    simpa [Real.dist_eq, abs_of_pos (weight_pos i)] using hN i hi)

/-- The cube is inserted into the actual supremum-norm c₀ space. -/
def printedCubeToC0 (z : Z) (hz : ‖z‖ = 1) (a : RealSequenceCube) : C₀(ℕ, Z) where
  toFun := printedCubeValue z a
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    rw [Filter.cocompact_eq_cofinite, Nat.cofinite_eq_atTop]
    exact printedCubeValue_tendsto z hz a

theorem continuous_printedCubeValue (z : Z) (i : ℕ) :
    Continuous (fun a : RealSequenceCube ↦ printedCubeValue z a i) := by
  by_cases h : i % 2 = 1
  · simp only [printedCubeValue, if_pos h]
    have hCoord : Continuous (fun a : RealSequenceCube ↦ (a (i / 2) : ℝ)) :=
      continuous_subtype_val.comp (continuous_apply (i / 2))
    exact (hCoord.div_const (weight i)).smul continuous_const
  · simpa only [printedCubeValue, if_neg h] using
      (continuous_const : Continuous fun _ : RealSequenceCube ↦ (0 : Z))

theorem continuous_printedCubeToC0 (z : Z) (hz : ‖z‖ = 1) :
    Continuous (printedCubeToC0 z hz) := by
  apply Metric.continuous_iff'.mpr
  intro a ε hε
  have hWeight : Tendsto (fun i : ℕ ↦ 1 / weight i) atTop (𝓝 0) := by
    simpa [weight] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hWeight (ε / 4) (by positivity)
  have hFinite : ∀ᶠ b in 𝓝 a, ∀ i : Fin N,
      dist (printedCubeValue z b i) (printedCubeValue z a i) < ε / 2 := by
    apply Filter.eventually_all.mpr
    intro i
    exact Metric.continuousAt_iff'.mp (continuous_printedCubeValue z i).continuousAt
      (ε / 2) (by positivity)
  filter_upwards [hFinite] with b hb
  rw [dist_eq_norm]
  suffices h : ‖printedCubeToC0 z hz b - printedCubeToC0 z hz a‖ ≤ ε / 2 by
    exact h.trans_lt (by linarith)
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  apply (BoundedContinuousFunction.norm_le (by positivity : 0 ≤ ε / 2)).2
  intro i
  change ‖printedCubeValue z b i - printedCubeValue z a i‖ ≤ ε / 2
  by_cases hi : i < N
  · rw [← dist_eq_norm]
    exact (hb ⟨i, hi⟩).le
  · have hSmall : 1 / weight i < ε / 4 := by
      simpa [Real.dist_eq, abs_of_pos (weight_pos i)] using
        hN i (le_of_not_gt hi)
    calc
      ‖printedCubeValue z b i - printedCubeValue z a i‖
          ≤ ‖printedCubeValue z b i‖ + ‖printedCubeValue z a i‖ := norm_sub_le _ _
      _ ≤ 1 / weight i + 1 / weight i := add_le_add (norm_printedCubeValue_le z hz b i)
        (norm_printedCubeValue_le z hz a i)
      _ ≤ ε / 2 := by linarith

theorem weight_smul_printedCubeToC0 (z : Z) (hz : ‖z‖ = 1) (a : RealSequenceCube) (i : ℕ) :
    weight i • printedCubeToC0 z hz a i =
      if i % 2 = 1 then (a (i / 2) : ℝ) • z else 0 := by
  change weight i • printedCubeValue z a i = _
  by_cases h : i % 2 = 1
  · simp only [printedCubeValue, if_pos h, smul_smul]
    rw [mul_div_cancel₀ _ (weight_pos i).ne']
  · simp [printedCubeValue, h]

theorem printedCube_weighted_row_converges_iff (z : Z) (hz : ‖z‖ = 1) (a : RealSequenceCube) :
    (∃ y, Tendsto (fun i : ℕ ↦ weight i • printedCubeToC0 z hz a i) atTop (𝓝 y)) ↔
      a ∈ c0CubeTrace := by
  constructor
  · rintro ⟨y, hy⟩
    have hEven : Tendsto (fun i : ℕ ↦ 2 * i) atTop atTop :=
      tendsto_atTop_atTop.mpr fun i ↦ ⟨i, fun j hj ↦ by omega⟩
    have hyZero : Tendsto (fun _ : ℕ ↦ (0 : Z)) atTop (𝓝 y) := by
      simpa [Function.comp_def, weight_smul_printedCubeToC0, Nat.mul_mod_right] using hy.comp hEven
    have hyEq : y = 0 := tendsto_nhds_unique hyZero tendsto_const_nhds
    subst y
    change Tendsto (fun n ↦ (a n : ℝ)) atTop (𝓝 0)
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hy ε hε
    refine ⟨N, fun i hi ↦ ?_⟩
    have h := hN (2 * i + 1) (by omega)
    rw [weight_smul_printedCubeToC0, if_pos (by omega : (2 * i + 1) % 2 = 1),
      show (2 * i + 1) / 2 = i by omega, dist_zero_right, norm_smul, hz, mul_one] at h
    simpa only [dist_zero_right] using h
  · intro h
    change Tendsto (fun n ↦ (a n : ℝ)) atTop (𝓝 0) at h
    refine ⟨0, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h ε hε
    refine ⟨2 * N, fun i hi ↦ ?_⟩
    rw [weight_smul_printedCubeToC0]
    split_ifs
    · rw [dist_zero_right, norm_smul, hz, mul_one]
      simpa only [dist_zero_right] using hN (i / 2) (by omega)
    · simpa only [dist_self] using hε

end

end Papers.ComplexityPolishSubgroups20261115.BanachTree
