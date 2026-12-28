module

public import Papers.PedersenFellMooreRanks.Helpers.KernelCoefficientApproximation

/-!
# Weak-star tests for the coefficients of a unit vector

Let ξ be a unit vector in the space of a unitary representation π of a locally compact group G. For
every compact subset Q of G there are finitely many elements of the group C*-algebra such that a
unit vector η of any unitary representation τ, whose vector state is close to that of ξ on these
elements, has coefficient ⟨η, τ(·)η⟩ uniformly close to ⟨ξ, π(·)ξ⟩ on Q. This is Raikov's theorem
that the weak-star topology on states agrees with uniform convergence on compact sets of the
corresponding positive definite functions.
-/

@[expose] public section

universe u v w

namespace Papers.PedersenFellMooreRanks

open MeasureTheory Measure Set Filter Topology Metric
open scoped InnerProductSpace

namespace CoefficientApproximation

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

/-- **Raikov's theorem.** For [a unit vector ξ](hyp:hξ) in the space of a unitary representation π,
[a compact set Q](hyp:hQ) and [ε > 0](hyp:hε), [there are finitely many elements of the full group
C*-algebra and a tolerance δ > 0 such that every unit vector η in the space of a unitary
representation τ whose vector state is within δ of that of ξ on these elements has coefficient
within ε of that of ξ on Q](goal). -/
theorem exists_tests_of_coefficient (π : StronglyContinuousUnitaryRepresentation.{u, v} G)
    {ξ : π.H} (hξ : ‖ξ‖ = 1) {Q : Set G} (hQ : IsCompact Q) {ε : ℝ} (hε : 0 < ε) :
    ∃ (t : Finset (FullGroupCStarAlgebra G)) (δ : ℝ), 0 < δ ∧
      ∀ (τ : StronglyContinuousUnitaryRepresentation.{u, w} G) (η : τ.H), ‖η‖ = 1 →
        (∀ a ∈ t, ‖⟪ξ, integratedForm G π a ξ⟫_ℂ - ⟪η, integratedForm G τ a η⟫_ℂ‖ < δ) →
          ∀ g ∈ Q, ‖⟪ξ, π.op g ξ⟫_ℂ - ⟪η, τ.op g η⟫_ℂ‖ < ε := by
  classical
  let δ : ℝ := ε / 7
  have hδ : 0 < δ := by positivity
  obtain ⟨f, hf⟩ : ∃ f : HaarL1 G, ‖ξ - integratedForm G π (canonical G f) ξ‖ < δ := by
    have h1 := π.isContractiveRepresentation.tendsto_approximateUnit (μ := haar) ξ
    obtain ⟨U, hU⟩ := (Metric.tendsto_nhds.mp h1 δ hδ).exists
    refine ⟨HaarConvolution.approximateUnit haar U, ?_⟩
    have h2 : integratedForm G π (canonical G (HaarConvolution.approximateUnit haar U)) =
      π.isContractiveRepresentation.integratedForm _ _ := integratedForm_canonical G π _
    rw [h2, ← dist_eq_norm, dist_comm]
    exact hU
  let c (g : G) : FullGroupCStarAlgebra G :=
    canonical G (HaarConvolution.leftTranslation haar g f)
  have hc : Continuous c := (continuous_canonical G).comp
    (HaarConvolution.isContractiveRepresentation_leftTranslation.continuous f)
  obtain ⟨t, -, ht, hcov⟩ := (hQ.image hc).finite_cover_balls hδ
  let b := canonical G f
  refine ⟨insert b (insert (star b * b) ht.toFinset), min δ (δ ^ 2), by positivity,
    fun τ η hn hη g hg ↦ ?_⟩
  let F (a : FullGroupCStarAlgebra G) : ℂ := ⟪η, integratedForm G τ a η⟫_ℂ
  let ω (a : FullGroupCStarAlgebra G) : ℂ := ⟪ξ, integratedForm G π a ξ⟫_ℂ
  have hF (a a') : F (a - a') = F a - F a' := by
    simp only [F, map_sub, sub_apply, inner_sub_right]
  have hω (a a') : ω (a - a') = ω a - ω a' := by
    simp only [ω, map_sub, sub_apply, inner_sub_right]
  have h1 : ‖⟪ξ, π.op g ξ⟫_ℂ - ω (c g)‖ ≤ δ := by
    refine (norm_coefficient_sub_le π g f ξ).trans ?_
    rw [hξ, one_mul]
    exact hf.le
  have h2 : ‖ω (c g) - F (c g)‖ ≤ 3 * δ := by
    obtain ⟨a, ha, hag⟩ := mem_iUnion₂.mp (hcov (mem_image_of_mem c hg))
    rw [mem_ball_iff_norm] at hag
    have h3 : ‖ω a - F a‖ ≤ δ :=
      (hη a (by simp [ha])).le.trans (min_le_left _ _)
    have h4 : ‖ω (c g - a)‖ ≤ δ := by
      refine (norm_vectorFunctional_le _ _ _).trans ?_
      rw [hξ, one_pow, one_mul]
      exact hag.le
    have h5 : ‖F (c g - a)‖ ≤ δ := by
      refine (norm_vectorFunctional_le _ _ _).trans ?_
      rw [hn, one_pow, one_mul]
      exact hag.le
    have h6 : ω (c g) - F (c g) = ω (c g - a) + (ω a - F a) - F (c g - a) := by
      rw [hF, hω]
      ring
    rw [h6]
    calc _ ≤ ‖ω (c g - a)‖ + ‖ω a - F a‖ + ‖F (c g - a)‖ :=
          (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ ≤ 3 * δ := by linarith
  have h7 : ‖⟪η, τ.op g η⟫_ℂ - F (c g)‖ ≤ 2 * δ := by
    refine (norm_coefficient_sub_le τ g f η).trans ?_
    rw [hn, one_mul]
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    have h9 : ‖ω b - F b‖ ≤ δ ^ 2 := (hη b (by simp)).le.trans (min_le_right _ _)
    have h10 : ‖ω (star b * b) - F (star b * b)‖ ≤ δ ^ 2 :=
      (hη _ (by simp)).le.trans (min_le_right _ _)
    have h11 : ‖ξ - integratedForm G π b ξ‖ ^ 2 ≤ δ ^ 2 := by gcongr
    rw [norm_sub_sq_eq, hξ] at h11
    have h12 := (Complex.abs_re_le_norm _).trans h9
    have h13 := (Complex.abs_re_le_norm _).trans h10
    rw [Complex.sub_re, abs_le] at h12 h13
    rw [norm_sub_sq_eq, hn]
    change 1 ^ 2 - 2 * (ω b).re + (ω (star b * b)).re ≤ δ ^ 2 at h11
    change 1 ^ 2 - 2 * (F b).re + (F (star b * b)).re ≤ (2 * δ) ^ 2
    linarith [h12.1, h12.2, h13.1, h13.2]
  have h15 : ⟪ξ, π.op g ξ⟫_ℂ - ⟪η, τ.op g η⟫_ℂ =
      (⟪ξ, π.op g ξ⟫_ℂ - ω (c g)) + (ω (c g) - F (c g)) - (⟪η, τ.op g η⟫_ℂ - F (c g)) := by ring
  rw [h15]
  calc _ ≤ ‖⟪ξ, π.op g ξ⟫_ℂ - ω (c g)‖ + ‖ω (c g) - F (c g)‖ + ‖⟪η, τ.op g η⟫_ℂ - F (c g)‖ :=
        (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ 6 * δ := by linarith
    _ < ε := by simp only [δ]; linarith

end CoefficientApproximation

end Papers.PedersenFellMooreRanks
