module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.LimitHyperplaneCorrection
public import Papers.ComplexityPolishSubgroups20261115.Helpers.LimitDifferenceSuccessorGaugeStage

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.LimitDifference

open Filter Set Topology TopologicalSpace
open scoped Pointwise

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [AddCommGroup H] [Module ℝ H] [UniformSpace H] [IsUniformAddGroup H] [T1Space H]
  [ContinuousSMul ℝ H]

omit [UniformSpace H] [IsUniformAddGroup H] [T1Space H] [ContinuousSMul ℝ H] in
private theorem add_mem_double_half_dilate {C : Set H} (hC : Convex ℝ C) {r : ℝ}
    {x y : H} (hx : x ∈ (r / 2) • C) (hy : y ∈ (r / 2) • C) :
    x + y ∈ r • C := by
  obtain ⟨x₀, hx₀, rfl⟩ := mem_smul_set.mp hx
  obtain ⟨y₀, hy₀, rfl⟩ := mem_smul_set.mp hy
  refine mem_smul_set.mpr ⟨(1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • y₀,
    hC hx₀ hy₀ (by norm_num) (by norm_num) (by norm_num), ?_⟩
  rw [smul_add, smul_smul, smul_smul, show r * (1 / 2) = r / 2 by ring]

/-- The actual gauge convergence gives equality of the first-stage carriers
for the hyperplane and original range. -/
theorem linearFirstStage_eq_hyperplane
    (R : E →L[ℝ] H) (f : E →L[ℝ] ℝ) (hf : ‖f‖ ≤ 1) (v : ℕ → E)
    (hvNorm : ∀ n, ‖v n‖ ≤ 1) (hvEval : ∀ n, f (v n) = 1)
    (hv : letI := operatorGaugeTopology R
      Tendsto (fun n ↦ operatorIntoGauge R (v n)) atTop (𝓝 0)) :
    linearFirstStage (R.comp f.ker.subtypeL) = linearFirstStage R := by
  let S := R.comp f.ker.subtypeL
  letI := operatorGaugeNormedAddCommGroup R
  letI := operatorGaugeNormedSpace R
  letI := operatorGaugeUniformSpace R
  letI := operatorGaugeTopology R
  have hAmbient : Tendsto (fun n ↦ R (v n)) atTop (𝓝 0) := by
    have h := ((operatorGaugeInclusion R).continuous.tendsto 0).comp hv
    rw [map_zero] at h
    change Tendsto (fun n ↦ R (v n)) atTop (𝓝 0) at h
    exact h
  have hDisk : operatorGaugeDisk S ⊆ operatorGaugeDisk R ∧
      operatorGaugeDisk R ⊆ (2 : ℝ) • operatorGaugeDisk S :=
    limitHyperplane_closed_ball_comparison R f hf v hvNorm hvEval hAmbient
  have hDouble {r : ℝ} {x : H} (hx : x ∈ (r / 4) • operatorGaugeDisk R) :
      x ∈ (r / 2) • operatorGaugeDisk S := by
    obtain ⟨b, hb, rfl⟩ := mem_smul_set.mp hx
    obtain ⟨c, hc, rfl⟩ := mem_smul_set.mp (hDisk.2 hb)
    exact mem_smul_set.mpr ⟨c, hc, by rw [smul_smul, show r / 4 * 2 = r / 2 by ring]⟩
  ext z
  rw [mem_linearFirstStage_iff, mem_linearFirstStage_iff]
  constructor
  · intro hz r hr
    obtain ⟨a, ha⟩ := hz r hr
    rw [closure_image_closedBall_eq_dilate S hr] at ha
    rw [closure_image_closedBall_eq_dilate R hr]
    refine ⟨(a : E), ?_⟩
    exact (smul_set_mono hDisk.1) ha
  · intro hz r hr
    have hr₁ : 0 < r / 4 := by positivity
    obtain ⟨a, ha⟩ := hz (r / 4) hr₁
    rw [closure_image_closedBall_eq_dilate R hr₁] at ha
    have hT : Tendsto (fun n ↦ f a • operatorIntoGauge R (v n)) atTop (𝓝 0) := by
      simpa only [smul_zero] using hv.const_smul (f a)
    obtain ⟨n, hn⟩ := (hT.eventually (Metric.ball_mem_nhds (0 : operatorGaugeSubmodule R) hr₁)).exists
    have hNorm : ‖f a • operatorIntoGauge R (v n)‖ ≤ r / 4 := by
      exact le_of_lt (by simpa only [Metric.mem_ball, dist_zero_right] using hn)
    have hSmall : f a • R (v n) ∈ (r / 4) • operatorGaugeDisk R :=
      (operatorGauge_norm_le_iff_mem_dilate R hr₁ _).mp hNorm
    have hKer : f (a - f a • v n) = 0 := by
      rw [map_sub, map_smul, hvEval, smul_eq_mul, mul_one, sub_self]
    refine ⟨⟨a - f a • v n, hKer⟩, ?_⟩
    rw [closure_image_closedBall_eq_dilate S hr]
    change z - R (a - f a • v n) ∈ r • operatorGaugeDisk S
    rw [map_sub, map_smul, show z - (R a - f a • R (v n)) =
      (z - R a) + f a • R (v n) by abel]
    exact add_mem_double_half_dilate (operatorGaugeDisk_convex S) (hDouble ha) (hDouble hSmall)

variable [CompleteSpace E] [SeparableSpace E] [IsTopologicalGroup (Multiplicative H)]
  [PolishSpace (Multiplicative H)]

/-- The first Solecki subgroups agree with their canonical topologies. -/
theorem soleckiFirstPolishSubgroup_eq_hyperplane
    (R : E →L[ℝ] H) (hR : Function.Injective R) (f : E →L[ℝ] ℝ)
    (hf : ‖f‖ ≤ 1) (v : ℕ → E) (hvNorm : ∀ n, ‖v n‖ ≤ 1)
    (hvEval : ∀ n, f (v n) = 1)
    (hv : letI := operatorGaugeTopology R
      Tendsto (fun n ↦ operatorIntoGauge R (v n)) atTop (𝓝 0)) :
    letI : CompleteSpace f.ker := f.isClosed_ker.completeSpace_coe
    soleckiFirstPolishSubgroup (PolishSubgroup.ofContinuousInjectiveLinearMap
      (R.comp f.ker.subtypeL).toLinearMap (R.comp f.ker.subtypeL).continuous
      (hR.comp Subtype.val_injective)) =
      soleckiFirstPolishSubgroup
        (PolishSubgroup.ofContinuousInjectiveLinearMap R.toLinearMap R.continuous hR) := by
  letI : CompleteSpace f.ker := f.isClosed_ker.completeSpace_coe
  let S := R.comp f.ker.subtypeL
  have hS : Function.Injective S := fun _ _ h ↦ Subtype.ext (hR h)
  change soleckiFirstPolishSubgroup
      (PolishSubgroup.ofContinuousInjectiveLinearMap S.toLinearMap S.continuous hS) =
    soleckiFirstPolishSubgroup
      (PolishSubgroup.ofContinuousInjectiveLinearMap R.toLinearMap R.continuous hR)
  apply PolishSubgroup.eq_of_subgroup_eq
  ext z
  change z ∈ ((soleckiFirstPolishSubgroup
      (PolishSubgroup.ofContinuousInjectiveLinearMap S.toLinearMap S.continuous hS)).subgroup :
      Set (Multiplicative H)) ↔
    z ∈ ((soleckiFirstPolishSubgroup
      (PolishSubgroup.ofContinuousInjectiveLinearMap R.toLinearMap R.continuous hR)).subgroup :
      Set (Multiplicative H))
  rw [soleckiFirstPolishSubgroup_carrier, soleckiFirstPolishSubgroup_carrier,
    ← linearFirstStage_eq_soleckiFirst S hS,
    ← linearFirstStage_eq_soleckiFirst R hR,
    linearFirstStage_eq_hyperplane R f hf v hvNorm hvEval hv]

end Papers.ComplexityPolishSubgroups20261115.LimitDifference
