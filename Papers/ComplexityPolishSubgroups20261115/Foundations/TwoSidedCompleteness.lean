module

public import Mathlib.Topology.Algebra.IsUniformGroup.Basic
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Metrizable.CompletelyMetrizable
public import Mathlib.Topology.MetricSpace.Polish

/-!
# Completeness of Polish groups in the two-sided uniformity

A sequence in a topological group is two-sided Cauchy if its left and its right differences
tend to the identity. In a completely metrizable group such a sequence converges. Conversely a
separable first countable Hausdorff group in which these sequences converge is Polish.
-/

public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Filter Topology TopologicalSpace
open scoped Uniformity

/-- In a completely metrizable topological group [every sequence](hyp:g) whose
[left](hyp:hL) and [right](hyp:hR) differences tend to the identity [converges](goal). -/
theorem exists_tendsto_of_twoSided_cauchy {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [IsCompletelyMetrizableSpace G] (g : ℕ → G)
    (hL : Tendsto (fun p : ℕ × ℕ ↦ (g p.1)⁻¹ * g p.2) atTop (𝓝 1))
    (hR : Tendsto (fun p : ℕ × ℕ ↦ g p.1 * (g p.2)⁻¹) atTop (𝓝 1)) :
    ∃ x, Tendsto g atTop (𝓝 x) := by
  let := upgradeIsCompletelyMetrizable G
  -- the points near which the translated sequence is uniformly Cauchy up to `ε`
  let U (ε : ℝ) : Set G := {x | ∃ N, ∀ᶠ y in 𝓝 x, ∀ n ≥ N, ∀ m ≥ N, dist (y * g n) (y * g m) < ε}
  have hUO (ε : ℝ) : IsOpen (U ε) := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨N, hN⟩
    filter_upwards [hN.eventually_nhds] with y hy using ⟨N, hy⟩
  have hUD (ε : ℝ) (hε : 0 < ε) : Dense (U ε) := by
    intro z
    rw [mem_closure_iff_nhds]
    intro O hO
    -- a point `w = z * g M` with `w * (g n)⁻¹` in `O` for all large `n`
    have h1 : ∀ᶠ p : ℕ × ℕ in atTop, z * (g p.1 * (g p.2)⁻¹) ∈ interior O := by
      have : Tendsto (fun p : ℕ × ℕ ↦ z * (g p.1 * (g p.2)⁻¹)) atTop (𝓝 (z * 1)) :=
        tendsto_const_nhds.mul hR
      rw [mul_one] at this
      exact this (interior_mem_nhds.mpr hO)
    obtain ⟨⟨M₁, M₂⟩, hM⟩ := eventually_atTop.mp h1
    set M := max M₁ M₂
    set w := z * g M with hw
    obtain ⟨V, hVO, hV1, hV⟩ : ∃ V : Set G, IsOpen V ∧ (1 : G) ∈ V ∧
        ∀ a ∈ V, ∀ b ∈ V, w * a * b ∈ Metric.ball w (ε / 2) := by
      have hC : (fun x ↦ w * x) ⁻¹' Metric.ball w (ε / 2) ∈ 𝓝 (1 : G) :=
        (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds
          (by simpa using Metric.ball_mem_nhds w (half_pos hε))
      obtain ⟨V, hVO, hV1, hV⟩ := exists_open_nhds_one_split hC
      exact ⟨V, hVO, hV1, fun a ha b hb ↦ by simpa [mul_assoc] using hV a ha b hb⟩
    have h2 : ∀ᶠ p : ℕ × ℕ in atTop, (g p.1)⁻¹ * g p.2 ∈ V := hL (hVO.mem_nhds hV1)
    obtain ⟨⟨K₁, K₂⟩, hK⟩ := eventually_atTop.mp h2
    set N := max M (max K₁ K₂)
    have hyO : w * (g N)⁻¹ ∈ interior O := by
      have := hM (M, N) ⟨le_max_left _ _, (le_max_right M₁ M₂).trans (le_max_left _ _)⟩
      simpa [hw, mul_assoc] using this
    refine ⟨w * (g N)⁻¹, interior_subset hyO, N, ?_⟩
    have hNear : ∀ᶠ y in 𝓝 (w * (g N)⁻¹), w⁻¹ * (y * g N) ∈ V := by
      have hc : Continuous fun y ↦ w⁻¹ * (y * g N) := by fun_prop
      exact hc.continuousAt.preimage_mem_nhds (hVO.mem_nhds (by simpa using hV1))
    filter_upwards [hNear] with y hy n hn m hm
    have key (n : ℕ) (hn : N ≤ n) : dist (y * g n) w < ε / 2 := by
      have hd : (g N)⁻¹ * g n ∈ V := hK (N, n)
        ⟨(le_max_left K₁ K₂).trans (le_max_right _ _),
          ((le_max_right K₁ K₂).trans (le_max_right _ _)).trans hn⟩
      simpa [mul_assoc] using hV _ hy _ hd
    calc dist (y * g n) (y * g m) ≤ dist (y * g n) w + dist (y * g m) w :=
          dist_triangle_right _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (key n hn) (key m hm)
      _ = ε := add_halves ε
  obtain ⟨x, hx⟩ := (dense_iInter_of_isOpen_nat (fun k : ℕ ↦ hUO (1 / ((k : ℝ) + 1)))
    (fun k ↦ hUD _ Nat.one_div_pos_of_nat)).nonempty
  rw [mem_iInter] at hx
  have hC : CauchySeq fun n ↦ x * g n := by
    refine Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := hx k
    exact ⟨N, fun m hm n hn ↦ (hN.self_of_nhds m hm n hn).trans hk⟩
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hC
  refine ⟨x⁻¹ * y, ?_⟩
  simpa using (tendsto_const_nhds (x := x⁻¹)).mul hy

/-- A separable first countable Hausdorff topological group in which [every sequence with left and
right differences tending to the identity converges](hyp:h) [is Polish](goal). -/
theorem polishSpace_of_twoSided_complete {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SeparableSpace G] [T0Space G] [(𝓝 (1 : G)).IsCountablyGenerated]
    (h : ∀ g : ℕ → G, Tendsto (fun p : ℕ × ℕ ↦ (g p.1)⁻¹ * g p.2) atTop (𝓝 1) →
      Tendsto (fun p : ℕ × ℕ ↦ g p.1 * (g p.2)⁻¹) atTop (𝓝 1) → ∃ x, Tendsto g atTop (𝓝 x)) :
    PolishSpace G := by
  have hU : (IsTopologicalGroup.leftUniformSpace G ⊓
      IsTopologicalGroup.rightUniformSpace G).toTopologicalSpace = ‹TopologicalSpace G› :=
    UniformSpace.toTopologicalSpace_inf.trans (inf_idem _)
  let u : UniformSpace G := (IsTopologicalGroup.leftUniformSpace G ⊓
    IsTopologicalGroup.rightUniformSpace G).replaceTopology hU.symm
  have hu : 𝓤 G = comap (fun p : G × G ↦ p.1⁻¹ * p.2) (𝓝 1) ⊓
      comap (fun p : G × G ↦ p.2 * p.1⁻¹) (𝓝 1) := by
    rfl
  have : (𝓤 G).IsCountablyGenerated := by rw [hu]; infer_instance
  have : CompleteSpace G := by
    refine UniformSpace.complete_of_cauchySeq_tendsto fun g hg ↦ ?_
    rw [cauchySeq_iff_tendsto, hu, tendsto_inf, tendsto_comap_iff, tendsto_comap_iff] at hg
    refine h g hg.1 ?_
    have hSwap : Tendsto (Prod.swap : ℕ × ℕ → ℕ × ℕ) atTop atTop := by
      rw [← prod_atTop_atTop_eq]
      exact tendsto_snd.prodMk tendsto_fst
    exact hg.2.comp hSwap
  have : MetrizableSpace G := UniformSpace.metrizableSpace
  have : IsCompletelyMetrizableSpace G := IsCompletelyMetrizableSpace.of_completeSpace_metrizable
  infer_instance

end Papers.ComplexityPolishSubgroups20261115
