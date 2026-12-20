module

public import Mathlib.Topology.MetricSpace.CantorScheme
public import Mathlib.Topology.Instances.ENNReal.Lemmas

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115

open Set Filter Topology
open scoped ENNReal

variable {Z : Type*} [MetricSpace Z]

/-- A shrinking closed cover obtained by repeatedly intersecting with balls
about a dense sequence. At each node the children again cover it. -/
noncomputable def closedCoverScheme (center : ℕ → Z) : List ℕ → Set Z
  | [] => univ
  | k :: s => closedCoverScheme center s ∩ Metric.closedEBall (center k) ((1 / 2 : ℝ≥0∞) ^ s.length)

theorem isClosed_closedCoverScheme (center : ℕ → Z) (s : List ℕ) :
    IsClosed (closedCoverScheme center s) := by
  induction s with
  | nil => exact isClosed_univ
  | cons k s ih => exact ih.inter Metric.isClosed_closedEBall

theorem closedCoverScheme_antitone (center : ℕ → Z) : CantorScheme.Antitone (closedCoverScheme center) :=
  fun _ _ ↦ inter_subset_left

theorem closedCoverScheme_cover (center : ℕ → Z) (hDense : DenseRange center) (s : List ℕ) :
    (⋃ k, closedCoverScheme center (k :: s)) = closedCoverScheme center s := by
  refine iUnion_subset (closedCoverScheme_antitone center s) |>.antisymm ?_
  intro z hz
  let r : ℝ≥0∞ := (1 / 2 : ℝ≥0∞) ^ s.length
  have hr : 0 < r := ENNReal.pow_pos (ENNReal.div_pos (by norm_num) (by norm_num)) _
  obtain ⟨k, hk⟩ := hDense.exists_mem_open Metric.isOpen_eball ⟨z, Metric.mem_eball_self hr⟩
  refine mem_iUnion.mpr ⟨k, hz, ?_⟩
  rw [Metric.mem_closedEBall, edist_comm]
  exact (Metric.mem_eball.mp hk).le

theorem closedCoverScheme_vanishingDiam (center : ℕ → Z) :
    CantorScheme.VanishingDiam (closedCoverScheme center) := by
  intro b
  have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ≥0∞) ^ n) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  have hTwo : Tendsto (fun n : ℕ ↦ 2 * (1 / 2 : ℝ≥0∞) ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hpow
      (Or.inr (by norm_num) : (0 : ℝ≥0∞) ≠ 0 ∨ (2 : ℝ≥0∞) ≠ ⊤)
  rw [ENNReal.tendsto_atTop_zero] at hTwo ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hTwo ε hε
  refine ⟨N + 1, fun n hn ↦ ?_⟩
  cases n with
  | zero => omega
  | succ n =>
    rw [PiNat.res_succ]
    have hSub : closedCoverScheme center (b n :: PiNat.res b n) ⊆
        Metric.closedEBall (center (b n)) ((1 / 2 : ℝ≥0∞) ^ (PiNat.res b n).length) :=
      inter_subset_right
    refine (Metric.ediam_mono hSub).trans (Metric.ediam_closedEBall_le.trans ?_)
    rw [PiNat.res_length]
    exact hN n (Nat.le_of_succ_le_succ hn)

end Papers.ComplexityPolishSubgroups20261115
