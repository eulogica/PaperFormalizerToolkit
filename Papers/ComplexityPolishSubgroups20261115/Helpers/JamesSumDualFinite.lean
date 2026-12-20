module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.NNNorm
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.JamesSumDual

open scoped ENNReal

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

variable {ι : Type*} [DecidableEq ι] {X : ι → Type*} [∀ i, NormedAddCommGroup (X i)]
  [∀ i, NormedSpace ℝ (X i)]

/-- The canonical operator norms on a dependent family of strong duals. -/
@[instance_reducible]
noncomputable def dualFamilyNormedAddCommGroup : ∀ i, NormedAddCommGroup (StrongDual ℝ (X i)) :=
  fun i ↦ ContinuousLinearMap.toNormedAddCommGroup (E := X i) (F := ℝ) (σ₁₂ := RingHom.id ℝ)

attribute [local instance] dualFamilyNormedAddCommGroup

@[instance_reducible]
noncomputable def dualFamilyNormedSpace : ∀ i, NormedSpace ℝ (StrongDual ℝ (X i)) :=
  fun i ↦ ContinuousLinearMap.toNormedSpace (E := X i) (F := ℝ) (σ₁₂ := RingHom.id ℝ)

attribute [local instance] dualFamilyNormedSpace

/-- The restriction of a functional on the sum to its actual single-coordinate copy. -/
noncomputable def coordinateRestriction (f : StrongDual ℝ (lp X 2)) (i : ι) : StrongDual ℝ (X i) :=
  f.comp (lp.singleContinuousLinearMap ℝ X 2 i)

@[simp] theorem coordinateRestriction_apply (f : StrongDual ℝ (lp X 2)) (i : ι) (x : X i) :
    coordinateRestriction f i x = f (lp.single 2 i x) := rfl

private theorem exists_unit_apply_ge_mul_norm {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (g : StrongDual ℝ B) {c : ℝ} (hc : c < 1) : ∃ x : B, ‖x‖ ≤ 1 ∧ c * ‖g‖ ≤ g x := by
  let : NormedAddCommGroup (StrongDual ℝ B) :=
    ContinuousLinearMap.toNormedAddCommGroup (E := B) (F := ℝ) (σ₁₂ := RingHom.id ℝ)
  by_cases hg : g = 0
  · subst g
    exact ⟨0, by simp, by simp⟩
  have hPos : 0 < ‖g‖ := norm_pos_iff.mpr hg
  have hlt : c * ‖g‖ < ‖g‖ := by
    simpa only [one_mul] using mul_lt_mul_of_pos_right hc hPos
  obtain ⟨x, hx, hValue⟩ := g.exists_lt_apply_of_lt_opNorm hlt
  rw [Real.norm_eq_abs] at hValue
  by_cases hxValue : 0 ≤ g x
  · refine ⟨x, hx.le, ?_⟩
    rw [abs_of_nonneg hxValue] at hValue
    exact hValue.le
  · refine ⟨-x, by simpa only [norm_neg] using hx.le, ?_⟩
    rw [map_neg]
    rw [abs_of_neg (lt_of_not_ge hxValue)] at hValue
    exact hValue.le

set_option maxHeartbeats 800000 in
/-- The squared norms of all finite families of coordinate restrictions are bounded by
the squared norm of the original functional. -/
theorem sum_sq_norm_coordinateRestriction_le (f : StrongDual ℝ (lp X 2)) (s : Finset ι) :
    ∑ i ∈ s, ‖coordinateRestriction f i‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  classical
  let g := coordinateRestriction f
  let A : ℝ := ∑ i ∈ s, ‖g i‖ ^ 2
  change A ≤ ‖f‖ ^ 2
  by_contra! hA
  have hPosA : 0 < A := (sq_nonneg ‖f‖).trans_lt hA
  have hPosRoot := Real.sqrt_pos.2 hPosA
  have hRootSq := Real.sq_sqrt hPosA.le
  have hNormLt : ‖f‖ < Real.sqrt A := by
    by_contra! hGe
    have hs := (sq_le_sq₀ (Real.sqrt_nonneg A) (norm_nonneg f)).2 hGe
    rw [hRootSq] at hs
    exact (not_lt_of_ge hs) hA
  have hRatio : ‖f‖ / Real.sqrt A < 1 :=
    (div_lt_iff₀ hPosRoot).2 (by simpa only [one_mul] using hNormLt)
  obtain ⟨c, hcBelow, hcAbove⟩ := exists_between hRatio
  have hNormBelow : ‖f‖ < c * Real.sqrt A := (div_lt_iff₀ hPosRoot).1 hcBelow
  choose x hxNorm hxVal using fun i ↦ exists_unit_apply_ge_mul_norm (g i) hcAbove
  let w : lp X 2 := ∑ i ∈ s, lp.single 2 i (‖g i‖ • x i)
  have hwSq : ‖w‖ ^ 2 = ∑ i ∈ s, ‖‖g i‖ • x i‖ ^ 2 := by
    simpa [w, ENNReal.toReal_ofNat, Real.rpow_natCast] using
      lp.norm_sum_single (p := (2 : ℝ≥0∞)) (E := X) (by norm_num)
        (fun i ↦ ‖g i‖ • x i) s
  have hwSqLe : ‖w‖ ^ 2 ≤ A := by
    rw [hwSq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi : ‖‖g i‖ • x i‖ ≤ ‖g i‖ := by
      rw [norm_smul, Real.norm_of_nonneg (norm_nonneg (g i))]
      exact mul_le_of_le_one_right (norm_nonneg _) (hxNorm i)
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 hi
  have hwNorm : ‖w‖ ≤ Real.sqrt A := by
    apply (sq_le_sq₀ (norm_nonneg w) (Real.sqrt_nonneg A)).1
    rwa [hRootSq]
  have hwLower : c * A ≤ f w := by
    change c * (∑ i ∈ s, ‖g i‖ ^ 2) ≤ f (∑ i ∈ s, lp.single 2 i (‖g i‖ • x i))
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← coordinateRestriction_apply f]
    change c * ‖g i‖ ^ 2 ≤ g i (‖g i‖ • x i)
    rw [map_smul, smul_eq_mul]
    nlinarith only [mul_le_mul_of_nonneg_left (hxVal i) (norm_nonneg (g i))]
  have hwUpper : f w ≤ ‖f‖ * Real.sqrt A :=
    (Real.le_norm_self _).trans ((f.le_opNorm w).trans (mul_le_mul_of_nonneg_left hwNorm (norm_nonneg _)))
  have hStrict : ‖f‖ * Real.sqrt A < c * A := calc
    ‖f‖ * Real.sqrt A < (c * Real.sqrt A) * Real.sqrt A := mul_lt_mul_of_pos_right hNormBelow hPosRoot
    _ = c * A := by rw [mul_assoc, ← pow_two, hRootSq]
  exact (not_lt_of_ge (hwLower.trans hwUpper)) hStrict

/-- The coordinate restrictions of a dual functional form a square-summable family. -/
noncomputable def lpTwoDualCoordinates (f : StrongDual ℝ (lp X 2)) :
    lp (fun i ↦ StrongDual ℝ (X i)) 2 := by
  refine ⟨coordinateRestriction f, memℓp_gen' (C := ‖f‖ ^ 2) ?_⟩
  intro s
  simpa [ENNReal.toReal_ofNat, Real.rpow_natCast] using sum_sq_norm_coordinateRestriction_le f s

@[simp] theorem lpTwoDualCoordinates_apply (f : StrongDual ℝ (lp X 2)) (i : ι) :
    lpTwoDualCoordinates f i = coordinateRestriction f i := rfl

theorem norm_lpTwoDualCoordinates_le (f : StrongDual ℝ (lp X 2)) : ‖lpTwoDualCoordinates f‖ ≤ ‖f‖ := by
  apply lp.norm_le_of_forall_sum_le (by norm_num) (norm_nonneg f)
  intro s
  simpa [ENNReal.toReal_ofNat, Real.rpow_natCast] using sum_sq_norm_coordinateRestriction_le f s

end Papers.ComplexityPolishSubgroups20261115.JamesSumDual
