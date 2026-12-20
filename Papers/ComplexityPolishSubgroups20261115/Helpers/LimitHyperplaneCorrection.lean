module

public import Papers.ComplexityPolishSubgroups20261115.TLimLemBall

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Filter BorelHierarchy
open scoped Topology Pointwise

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [AddCommGroup H] [Module ℝ H] [TopologicalSpace H]
  [IsTopologicalAddGroup H] [ContinuousSMul ℝ H]

/-- The manuscript's hyperplane corrections have controlled norm and keep
their original ambient limits along the small directions. -/
theorem limitHyperplaneCorrection (R : E →L[ℝ] H) (f : E →L[ℝ] ℝ)
    (hf : ‖f‖ ≤ 1) (v : ℕ → E) (hvNorm : ∀ n, ‖v n‖ ≤ 1)
    (hvEval : ∀ n, f (v n) = 1) (hv : Tendsto (fun n ↦ R (v n)) atTop (𝓝 0)) (x : E) :
    (∀ n, f (x - f x • v n) = 0 ∧ ‖x - f x • v n‖ ≤ 2 * ‖x‖) ∧
      Tendsto (fun n ↦ R (x - f x • v n)) atTop (𝓝 (R x)) := by
  constructor
  · intro n
    refine ⟨?_, ?_⟩
    · rw [map_sub, map_smul, hvEval, smul_eq_mul, mul_one, sub_self]
    · have hfx : ‖f x‖ ≤ ‖x‖ := (f.le_opNorm x).trans (by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hf (norm_nonneg x))
      calc
        ‖x - f x • v n‖ ≤ ‖x‖ + ‖f x‖ * ‖v n‖ := by
          simpa only [norm_smul] using norm_sub_le x (f x • v n)
        _ ≤ ‖x‖ + ‖f x‖ := add_le_add (le_refl _)
          (mul_le_of_le_one_right (norm_nonneg _) (hvNorm n))
        _ ≤ 2 * ‖x‖ := by linarith
  · have hConst : Tendsto (fun _ : ℕ ↦ R x) atTop (𝓝 (R x)) := tendsto_const_nhds
    have hT := hConst.sub (hv.const_smul (f x))
    simpa only [map_sub, map_smul, smul_zero, sub_zero] using hT

/-- The image of half of the original closed unit ball belongs to the
ambient closure of the hyperplane's actual closed unit ball. -/
theorem half_image_unitBall_subset_closure_hyperplane_unitBall
    (R : E →L[ℝ] H) (f : E →L[ℝ] ℝ)
    (hf : ‖f‖ ≤ 1) (v : ℕ → E) (hvNorm : ∀ n, ‖v n‖ ≤ 1)
    (hvEval : ∀ n, f (v n) = 1) (hv : Tendsto (fun n ↦ R (v n)) atTop (𝓝 0)) (x : E)
    (hx : ‖x‖ ≤ 1) :
    (1 / 2 : ℝ) • R x ∈ closure (((R.comp f.ker.subtypeL) : f.ker →L[ℝ] H) '' Metric.closedBall 0 1) := by
  obtain ⟨hBound, hT⟩ := limitHyperplaneCorrection R f hf v hvNorm hvEval hv x
  apply mem_closure_of_tendsto (hT.const_smul (1 / 2 : ℝ))
  apply Eventually.of_forall
  intro n
  have hzero : f ((1 / 2 : ℝ) • (x - f x • v n)) = 0 := by
    rw [map_smul, (hBound n).1, smul_zero]
  refine ⟨⟨(1 / 2 : ℝ) • (x - f x • v n), hzero⟩, ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right]
    change ‖(1 / 2 : ℝ) • (x - f x • v n)‖ ≤ 1
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith [(hBound n).2]
  · change R ((1 / 2 : ℝ) • (x - f x • v n)) = (1 / 2 : ℝ) • R (x - f x • v n)
    exact R.map_smul _ _

/-- The comparison of actual ambient closed unit-ball images, with the
factor two in the direction needed for the successor gauges. -/
theorem limitHyperplane_closed_ball_comparison
    (R : E →L[ℝ] H) (f : E →L[ℝ] ℝ)
    (hf : ‖f‖ ≤ 1) (v : ℕ → E) (hvNorm : ∀ n, ‖v n‖ ≤ 1)
    (hvEval : ∀ n, f (v n) = 1) (hv : Tendsto (fun n ↦ R (v n)) atTop (𝓝 0)) :
    let C₁ := closure (R '' Metric.closedBall 0 1)
    let C₂ := closure ((R.comp f.ker.subtypeL) '' Metric.closedBall 0 1)
    C₂ ⊆ C₁ ∧ C₁ ⊆ (2 : ℝ) • C₂ := by
  let C₂ := closure ((R.comp f.ker.subtypeL) '' Metric.closedBall 0 1)
  constructor
  · apply closure_mono
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨(z : E), ?_, rfl⟩
    simpa only [Metric.mem_closedBall, dist_zero_right, Submodule.norm_coe] using hz
  · have hClosed : IsClosed ((2 : ℝ) • C₂) :=
      (Homeomorph.smulOfNeZero (2 : ℝ) (by norm_num)).isClosedMap C₂ isClosed_closure
    apply closure_minimal _ hClosed
    rintro _ ⟨x, hx, rfl⟩
    have hxNorm : ‖x‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
    refine mem_smul_set.mpr ⟨(1 / 2 : ℝ) • R x,
      half_image_unitBall_subset_closure_hyperplane_unitBall R f hf v hvNorm hvEval hv x hxNorm, ?_⟩
    rw [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]

/-- The small directions force the hyperplane image to fail the second
additive bound in the specified ambient topology. -/
theorem not_isSigma_two_limitHyperplane_range [CompleteSpace E]
    (R : E →L[ℝ] H) (hInj : Function.Injective R) (f : E →L[ℝ] ℝ)
    (hf : ‖f‖ ≤ 1) (v : ℕ → E) (hvNorm : ∀ n, ‖v n‖ ≤ 1)
    (hvEval : ∀ n, f (v n) = 1) (hv : Tendsto (fun n ↦ R (v n)) atTop (𝓝 0)) :
    ¬ IsSigma H 2 (range (R.comp f.ker.subtypeL)) := by
  let : CompleteSpace f.ker := f.isClosed_ker.completeSpace_coe
  intro hSigma
  have hMem := (lim_lem_ball (R.comp f.ker.subtypeL)).mp hSigma
    (half_image_unitBall_subset_closure_hyperplane_unitBall R f hf v hvNorm hvEval hv (v 0) (hvNorm 0))
  obtain ⟨z, hz⟩ := hMem
  have hEq : (z : E) = (1 / 2 : ℝ) • v 0 := hInj (hz.trans (R.map_smul (1 / 2 : ℝ) (v 0)).symm)
  have hzero : f (z : E) = 0 := z.property
  rw [hEq, map_smul, hvEval, smul_eq_mul, mul_one] at hzero
  norm_num at hzero

end Papers.ComplexityPolishSubgroups20261115
