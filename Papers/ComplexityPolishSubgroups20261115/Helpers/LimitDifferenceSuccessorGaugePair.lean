module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.LimitDifferenceSuccessorGaugeComplete
public import Mathlib.Analysis.Normed.Operator.NormedSpace

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.LimitDifference

open Set Topology Bornology
open scoped Pointwise

variable {A H : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [AddCommGroup H] [Module ℝ H] [UniformSpace H] [IsUniformAddGroup H] [T1Space H]
  [ContinuousSMul ℝ H] (R : A →L[ℝ] H)

/-- The ambient closure of the image of the actual closed Banach unit ball. -/
def operatorGaugeDisk : Set H := closure (R '' Metric.closedBall 0 1)

omit [T1Space H] in
theorem operatorGaugeDisk_convex : Convex ℝ (operatorGaugeDisk R) :=
  ((convex_closedBall (0 : A) 1).linear_image R.toLinearMap).closure

omit [IsUniformAddGroup H] [T1Space H] in
theorem operatorGaugeDisk_balanced : Balanced ℝ (operatorGaugeDisk R) := by
  apply Balanced.closure
  rw [balanced_iff_smul_mem]
  rintro a ha _ ⟨x, hx, rfl⟩
  have hBal : Balanced ℝ (Metric.closedBall (0 : A) 1) := balanced_closedBall_zero
  exact ⟨a • x, hBal.smul_mem ha hx, map_smul _ _ _⟩

omit [IsUniformAddGroup H] [T1Space H] [ContinuousSMul ℝ H] in
theorem operatorGaugeDisk_zero_mem : (0 : H) ∈ operatorGaugeDisk R :=
  subset_closure ⟨0, Metric.mem_closedBall_self zero_le_one, R.map_zero⟩

omit [IsUniformAddGroup H] [T1Space H] [ContinuousSMul ℝ H] in
theorem operatorGaugeDisk_closed : IsClosed (operatorGaugeDisk R) := isClosed_closure

omit [IsUniformAddGroup H] in
theorem operatorGaugeDisk_bounded : IsVonNBounded ℝ (operatorGaugeDisk R) :=
  ((NormedSpace.isVonNBounded_closedBall ℝ A 1).image R).closure

/-- The literal finite-gauge submodule for a continuous linear image. -/
abbrev operatorGaugeSubmodule : Submodule ℝ H :=
  finiteGaugeSubmodule (operatorGaugeDisk R) (operatorGaugeDisk_convex R)
    (operatorGaugeDisk_balanced R) (operatorGaugeDisk_zero_mem R)

theorem operatorGaugeSubmodule_eq_union :
    (operatorGaugeSubmodule R : Set H) =
      ⋃ n : ℕ, ((n : ℝ) + 1) • operatorGaugeDisk R :=
  finiteGaugeSubmodule_coe_eq_iUnion (operatorGaugeDisk R) (operatorGaugeDisk_convex R)
    (operatorGaugeDisk_balanced R) (operatorGaugeDisk_zero_mem R)

noncomputable abbrev operatorGaugeNormedAddCommGroup : NormedAddCommGroup (operatorGaugeSubmodule R) :=
  finiteGaugeNormedAddCommGroup (operatorGaugeDisk R) (operatorGaugeDisk_convex R)
    (operatorGaugeDisk_balanced R) (operatorGaugeDisk_zero_mem R)
    (operatorGaugeDisk_closed R) (operatorGaugeDisk_bounded R)

noncomputable abbrev operatorGaugeUniformSpace : UniformSpace (operatorGaugeSubmodule R) :=
  (operatorGaugeNormedAddCommGroup R).toMetricSpace.toUniformSpace

noncomputable abbrev operatorGaugeTopology : TopologicalSpace (operatorGaugeSubmodule R) :=
  (operatorGaugeUniformSpace R).toTopologicalSpace

noncomputable abbrev operatorGaugeNormedSpace :
    letI := operatorGaugeNormedAddCommGroup R
    NormedSpace ℝ (operatorGaugeSubmodule R) :=
  finiteGaugeNormedSpace (operatorGaugeDisk R) (operatorGaugeDisk_convex R)
    (operatorGaugeDisk_balanced R) (operatorGaugeDisk_zero_mem R)
    (operatorGaugeDisk_closed R) (operatorGaugeDisk_bounded R)

theorem operatorGauge_completeSpace [CompleteSpace H] :
    @CompleteSpace (operatorGaugeSubmodule R) (operatorGaugeUniformSpace R) :=
  finiteGauge_completeSpace (operatorGaugeDisk R) (operatorGaugeDisk_convex R)
    (operatorGaugeDisk_balanced R) (operatorGaugeDisk_zero_mem R)
    (operatorGaugeDisk_closed R) (operatorGaugeDisk_bounded R)

theorem operatorGauge_norm_eq_gauge (x : operatorGaugeSubmodule R) :
    letI := operatorGaugeNormedAddCommGroup R
    ‖x‖ = gauge (operatorGaugeDisk R) x.val :=
  finiteGauge_norm_eq_gauge (operatorGaugeDisk R) (operatorGaugeDisk_convex R)
    (operatorGaugeDisk_balanced R) (operatorGaugeDisk_zero_mem R)
    (operatorGaugeDisk_closed R) (operatorGaugeDisk_bounded R) x

theorem operatorGauge_norm_le_iff_mem_dilate {r : ℝ} (hr : 0 < r) (x : operatorGaugeSubmodule R) :
    letI := operatorGaugeNormedAddCommGroup R
    ‖x‖ ≤ r ↔ x.val ∈ r • operatorGaugeDisk R :=
  finiteGauge_le_iff_mem_dilate (operatorGaugeDisk R) (operatorGaugeDisk_convex R)
    (operatorGaugeDisk_balanced R) (operatorGaugeDisk_zero_mem R) (operatorGaugeDisk_closed R) hr x

noncomputable def operatorGaugeInclusion :
    letI := operatorGaugeTopology R
    operatorGaugeSubmodule R →L[ℝ] H :=
  letI := operatorGaugeUniformSpace R
  letI := operatorGaugeTopology R
  ⟨(operatorGaugeSubmodule R).subtype,
    (finiteGauge_uniformContinuous_subtype (operatorGaugeDisk R) (operatorGaugeDisk_convex R)
      (operatorGaugeDisk_balanced R) (operatorGaugeDisk_zero_mem R)
      (operatorGaugeDisk_closed R) (operatorGaugeDisk_bounded R)).continuous⟩

theorem operatorGaugeInclusion_apply (x : operatorGaugeSubmodule R) :
    operatorGaugeInclusion R x = x.val := rfl

omit [IsUniformAddGroup H] [T1Space H] [ContinuousSMul ℝ H] in
theorem image_closedBall_eq_smul_unitBall {r : ℝ} (hr : 0 < r) :
    R '' Metric.closedBall 0 r = r • (R '' Metric.closedBall 0 1) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hxnorm : ‖x‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
    refine mem_smul_set.mpr ⟨R (r⁻¹ • x), ⟨r⁻¹ • x, ?_, rfl⟩, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
      simpa only [inv_mul_cancel₀ hr.ne'] using
        mul_le_mul_of_nonneg_left hxnorm (inv_nonneg.mpr hr.le)
    · rw [map_smul, smul_inv_smul₀ hr.ne']
  · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
    have hxnorm : ‖x‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
    refine ⟨r • x, ?_, map_smul _ _ _⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.le]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hxnorm hr.le

theorem closure_image_closedBall_eq_dilate {r : ℝ} (hr : 0 < r) :
    closure (R '' Metric.closedBall 0 r) = r • operatorGaugeDisk R := by
  rw [image_closedBall_eq_smul_unitBall R hr, closure_smul₀' hr.ne', operatorGaugeDisk]

theorem operator_mem_gauge (a : A) : R a ∈ operatorGaugeSubmodule R := by
  let r : ℝ := ‖a‖ + 1
  have hr : 0 < r := by dsimp [r]; positivity
  refine ⟨r, hr, ?_⟩
  rw [← closure_image_closedBall_eq_dilate R hr]
  exact subset_closure ⟨a, by rw [Metric.mem_closedBall, dist_zero_right]; exact le_add_of_nonneg_right zero_le_one,
    rfl⟩

noncomputable def operatorIntoGauge :
    letI := operatorGaugeTopology R
    A →L[ℝ] operatorGaugeSubmodule R := by
  letI := operatorGaugeNormedAddCommGroup R
  letI := operatorGaugeNormedSpace R
  letI := operatorGaugeTopology R
  let g : A →ₗ[ℝ] operatorGaugeSubmodule R :=
    R.toLinearMap.codRestrict (operatorGaugeSubmodule R) (operator_mem_gauge R)
  apply g.mkContinuous 1
  intro a
  rw [one_mul]
  by_cases ha : a = 0
  · simp [ha]
  · apply (operatorGauge_norm_le_iff_mem_dilate R (norm_pos_iff.mpr ha) (g a)).mpr
    change R a ∈ ‖a‖ • operatorGaugeDisk R
    rw [← closure_image_closedBall_eq_dilate R (norm_pos_iff.mpr ha)]
    exact subset_closure ⟨a, by simp [Metric.mem_closedBall, dist_zero_right], rfl⟩

theorem operatorIntoGauge_apply (a : A) : (operatorIntoGauge R a).val = R a := rfl

end Papers.ComplexityPolishSubgroups20261115.LimitDifference
