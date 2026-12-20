module

public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Algebra.Module.Basic

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Filter Topology

/-- On a first-countable real topological vector space, continuity of all
dual compositions of a linear map into a normed space implies continuity. -/
theorem linear_continuous_of_continuous_dual_compositions
    {X E : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousConstSMul ℝ X] [FirstCountableTopology X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : X →ₗ[ℝ] E) (h : ∀ φ : StrongDual ℝ E, Continuous fun x ↦ φ (g x)) :
    Continuous g := by
  obtain ⟨V, hV⟩ := (𝓝 (0 : X)).exists_antitone_basis
  let C (n : ℕ) : Set (StrongDual ℝ E) := {φ | ∀ x ∈ V n, ‖φ (g x)‖ ≤ 1}
  have hClosed (n : ℕ) : IsClosed (C n) := by
    have hEq : C n = ⋂ x : V n, {φ | ‖φ (g (x : X))‖ ≤ 1} := by
      ext φ
      simp [C]
    rw [hEq]
    exact isClosed_iInter fun x ↦
      isClosed_le (ContinuousLinearMap.apply ℝ ℝ (g (x : X))).continuous.norm continuous_const
  have hCover : ⋃ n, C n = univ := by
    ext φ
    simp only [mem_univ, iff_true, mem_iUnion]
    have hN : (fun x ↦ φ (g x)) ⁻¹' Metric.ball 0 1 ∈ 𝓝 (0 : X) := by
      apply (h φ).continuousAt.preimage_mem_nhds
      simpa only [map_zero] using Metric.ball_mem_nhds (0 : ℝ) zero_lt_one
    obtain ⟨n, -, hSub⟩ := hV.toHasBasis.mem_iff.mp hN
    refine ⟨n, fun x hx ↦ ?_⟩
    exact (show ‖φ (g x)‖ < 1 by
      simpa only [mem_preimage, Metric.mem_ball, dist_zero_right] using hSub hx).le
  obtain ⟨n, φ₀, hφInt⟩ := nonempty_interior_of_iUnion_of_closed hClosed hCover
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hφInt)
  have hφ : φ₀ ∈ C n := interior_subset hφInt
  let s : ℝ := r / 2
  have hs : 0 < s := div_pos hr (by norm_num)
  let B : ℝ := 2 / s
  have hB : 0 < B := div_pos (by norm_num) hs
  have hBound (x : X) (hx : x ∈ V n) : ‖g x‖ ≤ B := by
    obtain ⟨ψ, hψ, heq⟩ := exists_dual_vector'' ℝ (g x)
    have hNear : φ₀ + s • ψ ∈ Metric.ball φ₀ r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.le]
      calc
        s * ‖ψ‖ ≤ s * 1 := mul_le_mul_of_nonneg_left hψ hs.le
        _ = r / 2 := by rw [mul_one]
        _ < r := by linarith
    have hPlus : ‖(φ₀ + s • ψ) (g x)‖ ≤ 1 := hBall hNear x hx
    have hBase : ‖φ₀ (g x)‖ ≤ 1 := hφ x hx
    have hEval : s * ‖g x‖ ≤ 2 := by
      calc
        s * ‖g x‖ = ‖s * ψ (g x)‖ := by
          rw [heq]
          exact (Real.norm_of_nonneg (mul_nonneg hs.le (norm_nonneg (g x)))).symm
        _ = ‖(φ₀ + s • ψ) (g x) - φ₀ (g x)‖ := by
          simp only [add_apply, smul_apply, smul_eq_mul, add_sub_cancel_left]
        _ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
    exact (le_div_iff₀ hs).mpr (by linarith)
  apply continuous_of_continuousAt_zero g
  change Tendsto (fun x ↦ g x) (𝓝 (0 : X)) (𝓝 (g 0))
  rw [map_zero]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let a : ℝ := (ε / 2) / B
  have ha : 0 < a := div_pos (div_pos hε (by norm_num)) hB
  have hN : (fun x : X ↦ a⁻¹ • x) ⁻¹' V n ∈ 𝓝 (0 : X) := by
    apply (continuous_const_smul a⁻¹).continuousAt.preimage_mem_nhds
    simpa only [smul_zero] using hV.mem n
  filter_upwards [hN] with x hx
  have hxV : a⁻¹ • x ∈ V n := hx
  have hScaled : g x = a • g (a⁻¹ • x) := by
    rw [← map_smul, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  rw [dist_zero_right, hScaled, norm_smul, Real.norm_of_nonneg ha.le]
  calc
    a * ‖g (a⁻¹ • x)‖ ≤ a * B := mul_le_mul_of_nonneg_left (hBound _ hxV) ha.le
    _ = ε / 2 := div_mul_cancel₀ _ hB.ne'
    _ < ε := by linarith

end Papers.ComplexityPolishSubgroups20261115
