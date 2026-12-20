module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.LimitDifferenceSuccessorGaugePair

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.LimitDifference

open Set
open scoped Pointwise

variable {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [AddCommGroup H] [Module ℝ H]
  [UniformSpace H] [IsUniformAddGroup H] [T1Space H] [ContinuousSMul ℝ H]

omit [UniformSpace H] [IsUniformAddGroup H] [T1Space H] [ContinuousSMul ℝ H] in
private theorem mem_dilate_twice_of_disk_subset {C D : Set H} (h : C ⊆ (2 : ℝ) • D)
    {r : ℝ} {x : H} (hx : x ∈ r • C) : x ∈ (2 * r) • D := by
  obtain ⟨a, ha, rfl⟩ := mem_smul_set.mp hx
  obtain ⟨b, hb, rfl⟩ := mem_smul_set.mp (h ha)
  exact mem_smul_set.mpr ⟨b, hb, by rw [smul_smul, mul_comm]⟩

/-- Disk comparison identifies the finite vector carriers and bounds the two
gauge norms on each vector of their common carrier. -/
theorem operatorGauge_diskComparison_finiteGauge
    (R : E →L[ℝ] H) (S : F →L[ℝ] H)
    (hSR : operatorGaugeDisk S ⊆ operatorGaugeDisk R)
    (hRS : operatorGaugeDisk R ⊆ (2 : ℝ) • operatorGaugeDisk S) :
    operatorGaugeSubmodule S = operatorGaugeSubmodule R ∧
      (letI := operatorGaugeNormedAddCommGroup R
       letI := operatorGaugeNormedAddCommGroup S
       ∀ (x : operatorGaugeSubmodule R) (y : operatorGaugeSubmodule S), x.val = y.val →
         ‖x‖ ≤ ‖y‖ ∧ ‖y‖ ≤ 2 * ‖x‖) := by
  let := operatorGaugeNormedAddCommGroup R
  let := operatorGaugeNormedAddCommGroup S
  constructor
  · ext x
    change (∃ r : ℝ, 0 < r ∧ x ∈ r • operatorGaugeDisk S) ↔
      (∃ r : ℝ, 0 < r ∧ x ∈ r • operatorGaugeDisk R)
    exact ⟨fun ⟨r, hr, hx⟩ ↦ ⟨r, hr, smul_set_mono hSR hx⟩,
      fun ⟨r, hr, hx⟩ ↦ ⟨2 * r, by positivity, mem_dilate_twice_of_disk_subset hRS hx⟩⟩
  · intro x y h
    by_cases hx : x = 0
    · have hy : y = 0 := by
        apply Subtype.ext
        change y.val = (0 : H)
        rw [← h, hx]
        rfl
      simp [hx, hy]
    · have hy : y ≠ 0 := by
        intro hy
        apply hx
        apply Subtype.ext
        change x.val = (0 : H)
        rw [h, hy]
        rfl
      have hxNorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hyNorm : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have hxDisk := (operatorGauge_norm_le_iff_mem_dilate R hxNorm x).mp le_rfl
      have hyDisk := (operatorGauge_norm_le_iff_mem_dilate S hyNorm y).mp le_rfl
      constructor
      · apply (operatorGauge_norm_le_iff_mem_dilate R hyNorm x).mpr
        rw [h]
        exact smul_set_mono hSR hyDisk
      · apply (operatorGauge_norm_le_iff_mem_dilate S (by positivity : 0 < 2 * ‖x‖) y).mpr
        rw [← h]
        exact mem_dilate_twice_of_disk_subset hRS hxDisk

end Papers.ComplexityPolishSubgroups20261115.LimitDifference
