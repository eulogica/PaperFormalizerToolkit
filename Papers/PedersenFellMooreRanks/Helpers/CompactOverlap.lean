module

public import Papers.PedersenFellMooreRanks.Helpers.CompactGroupRepresentations

/-!
# Representations of a compact group with close coefficients

If a coefficient of a unitary representation τ of a compact group is uniformly close to a diagonal
coefficient of σ, then averaging a rank-one operator gives a nonzero operator that intertwines σ
and τ.
-/

@[expose] public section

universe u v

namespace Papers.PedersenFellMooreRanks

open MeasureTheory InnerProductSpace
open scoped InnerProductSpace

/-- [For a nonzero vector ζ](hyp:hζ) in the space of a unitary representation σ of a compact group,
[there is δ > 0 such that every unitary representation τ with a vector η whose diagonal coefficient
is uniformly within δ of that of ζ admits a nonzero operator intertwining σ and τ](goal). -/
theorem exists_intertwiner_of_coefficient_close {K : Type u} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] (σ : StronglyContinuousUnitaryRepresentation.{u, v} K)
    {ζ : σ.H} (hζ : ζ ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (τ : StronglyContinuousUnitaryRepresentation.{u, v} K) (η : τ.H),
      (∀ k, ‖⟪ζ, σ.op k ζ⟫_ℂ - ⟪η, τ.op k η⟫_ℂ‖ < δ) →
        ∃ T : σ.H →L[ℂ] τ.H, T ≠ 0 ∧ ∀ k v, T (σ.op k v) = τ.op k (T v) := by
  let : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  let μ : Measure K := Measure.haar
  let I : ℝ := ∫ x, ‖⟪ζ, σ.op x ζ⟫_ℂ‖ ^ 2 ∂μ
  have hI : 0 < I := CompactAverage.integral_norm_inner_sq_pos σ hζ
  let M : ℝ := μ.real Set.univ * ‖ζ‖ ^ 2
  have hM : 0 ≤ M := by positivity
  refine ⟨I / (M + 1), by positivity, fun τ η h ↦
    ⟨CompactAverage.average τ σ η ζ, fun h0 ↦ ?_, CompactAverage.average_op τ σ η ζ⟩⟩
  have h1 : ∫ x, ⟪σ.op x ζ, ζ⟫_ℂ * ⟪η, τ.op x η⟫_ℂ ∂μ = 0 := by
    rw [← CompactAverage.inner_average, h0, zero_apply, inner_zero_right]
  have h2 : ∫ x, ⟪σ.op x ζ, ζ⟫_ℂ * ⟪ζ, σ.op x ζ⟫_ℂ ∂μ = (I : ℂ) := by
    rw [← CompactAverage.inner_average, CompactAverage.inner_average_self]
  have hint (ρ : StronglyContinuousUnitaryRepresentation.{u, v} K) (v : ρ.H) :
      Integrable (fun x ↦ ⟪σ.op x ζ, ζ⟫_ℂ * ⟪v, ρ.op x v⟫_ℂ) μ :=
    (((σ.stronglyContinuous ζ).inner continuous_const).mul
      (continuous_const.inner (ρ.stronglyContinuous v))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have h3 : (I : ℂ) = ∫ x, ⟪σ.op x ζ, ζ⟫_ℂ * (⟪ζ, σ.op x ζ⟫_ℂ - ⟪η, τ.op x η⟫_ℂ) ∂μ := by
    simp only [mul_sub]
    rw [integral_sub (hint σ ζ) (hint τ η), h1, h2, sub_zero]
  have h4 : I ≤ M * (I / (M + 1)) := by
    calc I = ‖(I : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hI.le]
      _ ≤ ∫ _, ‖ζ‖ ^ 2 * (I / (M + 1)) ∂μ := by
        rw [h3]
        refine norm_integral_le_of_norm_le (integrable_const _) (.of_forall fun x ↦ ?_)
        rw [norm_mul]
        refine mul_le_mul ((norm_inner_le_norm _ _).trans_eq ?_) (h x).le (norm_nonneg _)
          (by positivity)
        rw [σ.norm_op, sq]
      _ = M * (I / (M + 1)) := by rw [integral_const, smul_eq_mul, mul_assoc]
  rw [mul_div_assoc', le_div_iff₀ (by positivity)] at h4
  nlinarith

end Papers.PedersenFellMooreRanks
