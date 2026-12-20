module

public import Papers.DixmierSpectra260926319v2.Certificate.CollapseTraceRankOne
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Coalescence of averaged unit-vector densities

Suppose that the same unitary approximant is eligible for invariance at
all sufficiently late stages. The rank-one trace-norm modulus and
contractivity then give the required eventual estimate.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Filter
open scoped Topology
open Toolkit.Foundations.Operator.Schatten

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SecondCountableTopology H]

/-- The convergence step of the matrix-stage averaging argument. -/
theorem tendsto_average_rankOne_diff_of_stage_approximation
    (avg : ℕ → (Schatten1 H →L[ℂ] Schatten1 H))
    (hContractive : ∀ n T, ‖avg n T‖ ≤ ‖T‖)
    {x y : H} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hApprox : ∀ ε : ℝ, 0 < ε → ∃ (m : ℕ) (U : H ≃ₗᵢ[ℂ] H),
      ‖U x - y‖ < ε ∧ ∀ n ≥ m,
        avg n (collapseRankOneDensity (U x)) = avg n (collapseRankOneDensity x)) :
    Tendsto (fun n => ‖avg n (collapseRankOneDensity x - collapseRankOneDensity y)‖)
      atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨m, U, hNear, hInvariant⟩ := hApprox (ε / 2) (div_pos hε (by norm_num))
  have hUx : ‖U x‖ = 1 := (U.norm_map x).trans hx
  filter_upwards [eventually_ge_atTop m] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hSame :
      avg n (collapseRankOneDensity x - collapseRankOneDensity y) =
        avg n (collapseRankOneDensity (U x) - collapseRankOneDensity y) := by
    rw [map_sub, map_sub, hInvariant n hn]
  rw [hSame]
  calc
    ‖avg n (collapseRankOneDensity (U x) - collapseRankOneDensity y)‖ ≤
        ‖collapseRankOneDensity (U x) - collapseRankOneDensity y‖ :=
      hContractive n _
    _ ≤ 2 * ‖U x - y‖ := norm_collapseRankOneDensity_sub_le hUx hy
    _ < ε := by linarith only [hNear]

end Papers.DixmierSpectra260926319v2.Certificate
