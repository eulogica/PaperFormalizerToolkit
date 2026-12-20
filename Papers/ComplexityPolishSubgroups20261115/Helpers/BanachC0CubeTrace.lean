module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceInteriorInsertionConvergenceObstruction

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Filter Topology BorelHierarchy SequenceGroups

noncomputable section

/-- The product cube with its actual product topology. -/
abbrev RealSequenceCube := ℕ → Set.Icc (-1 : ℝ) 1

/-- The trace of sequences tending to zero on the product cube. -/
def c0CubeTrace : Set RealSequenceCube :=
  {x | Tendsto (fun n ↦ (x n : ℝ)) atTop (𝓝 0)}

private def cubePulseAmplitudes (i : ℕ) : Multiplicative ℝ :=
  Multiplicative.ofAdd (1 / ((i : ℝ) + 1))

private def cubePulse (b : ℕ → ℕ → Bool) : RealSequenceCube :=
  fun n ↦ ⟨Multiplicative.toAdd (scaledBinaryPulse cubePulseAmplitudes b n), by
    unfold scaledBinaryPulse
    dsimp only
    split
    · change 1 / ((Nat.unpair (n / 2)).1 + 1 : ℝ) ∈ Icc (-1) 1
      constructor
      · have hn : (0 : ℝ) ≤ 1 / ((Nat.unpair (n / 2)).1 + 1) := by positivity
        linarith
      · apply (div_le_iff₀ (by positivity)).mpr
        simp only [one_mul]
        linarith [Nat.cast_nonneg (α := ℝ) (Nat.unpair (n / 2)).1]
    · change (0 : ℝ) ∈ Icc (-1) 1
      exact ⟨by norm_num, by norm_num⟩⟩

private theorem continuous_cubePulse : Continuous cubePulse := by
  apply continuous_pi
  intro n
  exact ((continuous_apply n).comp
    (continuous_scaledBinaryPulse cubePulseAmplitudes)).subtype_mk _

private theorem cubePulse_preimage_trace : cubePulse ⁻¹' c0CubeTrace = eventuallyZeroBoolRows := by
  have hAmplitude : Tendsto cubePulseAmplitudes atTop (𝓝 1) :=
    tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hNonzero (i : ℕ) : cubePulseAmplitudes i ≠ 1 := by
    change (1 / ((i : ℝ) + 1)) ≠ 0
    positivity
  ext b
  change Tendsto (fun n ↦ (cubePulse b n : ℝ)) atTop (𝓝 0) ↔ b ∈ eventuallyZeroBoolRows
  constructor
  · intro h
    exact (scaledBinaryPulse_converges_iff _ hAmplitude hNonzero b).mp ⟨1, h⟩
  · intro h
    obtain ⟨a, ha⟩ := (scaledBinaryPulse_converges_iff _ hAmplitude hNonzero b).mpr h
    have hOdd : Tendsto (fun n : ℕ ↦ 2 * n + 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun k ↦ ⟨k, fun n hn ↦ by omega⟩
    have hConst : (fun n : ℕ ↦ scaledBinaryPulse cubePulseAmplitudes b (2 * n + 1)) =
        fun _ ↦ (1 : Multiplicative ℝ) := funext (scaledBinaryPulse_odd cubePulseAmplitudes b)
    have hOne : Tendsto (fun _ : ℕ ↦ (1 : Multiplicative ℝ)) atTop (𝓝 a) :=
      hConst ▸ ha.comp hOdd
    have hEq : a = 1 := tendsto_nhds_unique hOne tendsto_const_nhds
    exact hEq ▸ ha

/-- The literal zero-limit trace is not in the third additive class of
the cube, by continuous reduction of the binary row obstruction. -/
-- @node: lem:lem-c0-cube-trace
lemma lem_c0_cube_trace : ¬ IsSigma RealSequenceCube 3 c0CubeTrace := by
  intro h
  exact not_isSigma_three_eventuallyZeroBoolRows (cubePulse_preimage_trace ▸ h.preimage continuous_cubePulse)

end

end Papers.ComplexityPolishSubgroups20261115
