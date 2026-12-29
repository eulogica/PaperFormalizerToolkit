module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Limits of contractions along an increasing sequence of subspaces

Let a Banach space A be the closure of an increasing union of images of isometries ι n : M n → A,
and let T n : M n → D be linear contractions that almost extend each other, with errors of a
convergent geometric series. Then the maps T n converge to a linear contraction of A.
-/

@[expose] public section

namespace Toolkit.Staging.NuclearCompressions

open Filter Topology Metric

variable {A D : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A] [NormedAddCommGroup D]
  [NormedSpace ℂ D] {M : ℕ → Type*} [∀ n, NormedAddCommGroup (M n)] [∀ n, NormedSpace ℂ (M n)]
  {ι : ∀ n, M n →ₗ[ℂ] A} {T : ∀ n, M n →ₗ[ℂ] D}

/-- [Isometries with increasing images](hyp:ι) and [linear contractions that extend each other up to
the errors 2⁻ⁿ](hyp:T) [form an almost coherent system](goal). -/
structure IsAlmostCoherent (ι : ∀ n, M n →ₗ[ℂ] A) (T : ∀ n, M n →ₗ[ℂ] D) : Prop where
  isometry : ∀ n x, ‖ι n x‖ = ‖x‖
  contraction : ∀ n x, ‖T n x‖ ≤ ‖x‖
  step : ∀ n x, ∃ y, ι (n + 1) y = ι n x ∧ ‖T (n + 1) y - T n x‖ ≤ (1 / 2 : ℝ) ^ n * ‖x‖
  dense : Dense (⋃ n, Set.range (ι n))

namespace IsAlmostCoherent

/-- [An element of a stage is an element of each later stage, and the values of the maps at it are
close](goal). -/
lemma exists_later (h : IsAlmostCoherent ι T) {n m : ℕ} (hnm : n ≤ m) (x : M n) :
    ∃ y : M m, ι m y = ι n x ∧ ‖T m y - T n x‖ ≤ (2 * (1 / 2 : ℝ) ^ n - 2 * (1 / 2) ^ m) * ‖x‖ := by
  induction m, hnm using Nat.le_induction with
  | base => exact ⟨x, rfl, by simp⟩
  | succ m hnm ih =>
    obtain ⟨y, hy, hT⟩ := ih
    obtain ⟨z, hz, hz'⟩ := h.step m y
    refine ⟨z, hz.trans hy, ?_⟩
    have h1 : ‖y‖ = ‖x‖ := by rw [← h.isometry, hy, h.isometry]
    rw [h1] at hz'
    calc ‖T (m + 1) z - T n x‖ ≤ ‖T (m + 1) z - T m y‖ + ‖T m y - T n x‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (1 / 2 : ℝ) ^ m * ‖x‖ + (2 * (1 / 2 : ℝ) ^ n - 2 * (1 / 2) ^ m) * ‖x‖ :=
          add_le_add hz' hT
      _ = _ := by ring

lemma norm_sub_le_of_le (h : IsAlmostCoherent ι T) {n m : ℕ} (hnm : n ≤ m) (x : M n) (y : M m) :
    ‖T m y - T n x‖ ≤ ‖ι m y - ι n x‖ + 2 * (1 / 2 : ℝ) ^ n * ‖x‖ := by
  obtain ⟨z, hz, hz'⟩ := h.exists_later hnm x
  have h1 : ‖T m y - T m z‖ ≤ ‖ι m y - ι n x‖ := by
    rw [← map_sub, ← hz, ← map_sub, h.isometry]
    exact h.contraction m _
  have h2 : (2 * (1 / 2 : ℝ) ^ n - 2 * (1 / 2) ^ m) * ‖x‖ ≤ 2 * (1 / 2 : ℝ) ^ n * ‖x‖ :=
    mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) (norm_nonneg _)
  exact (norm_sub_le_norm_sub_add_norm_sub _ (T m z) _).trans (add_le_add h1 (hz'.trans h2))

lemma tendsto_error {x : ∀ n, M n} {a : A} (h : IsAlmostCoherent ι T)
    (hx : Tendsto (fun n ↦ ι n (x n)) atTop (𝓝 a)) :
    Tendsto (fun n ↦ 2 * (1 / 2 : ℝ) ^ n * ‖x n‖) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n ↦ 2 * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul 2
    rwa [mul_zero] at h2
  have h3 := h1.mul hx.norm
  rw [zero_mul] at h3
  exact h3.congr fun n ↦ by rw [h.isometry]

/-- [The values along a convergent sequence of elements of the stages](hyp:hx) [form a Cauchy
sequence](goal). -/
lemma cauchySeq (h : IsAlmostCoherent ι T) {x : ∀ n, M n} {a : A}
    (hx : Tendsto (fun n ↦ ι n (x n)) atTop (𝓝 a)) : CauchySeq fun n ↦ T n (x n) := by
  refine Metric.cauchySeq_iff'.mpr fun ε hε ↦ ?_
  have h1 := hx.cauchySeq
  rw [Metric.cauchySeq_iff] at h1
  obtain ⟨N, hN⟩ := h1 (ε / 2) (half_pos hε)
  obtain ⟨n, hn, hnN⟩ := (((h.tendsto_error hx).eventually (gt_mem_nhds (half_pos hε))).and
    (eventually_ge_atTop N)).exists
  refine ⟨n, fun m hm ↦ ?_⟩
  have h2 := hN m (hnN.trans hm) n hnN
  rw [dist_eq_norm] at h2 ⊢
  exact (h.norm_sub_le_of_le hm (x n) (x m)).trans_lt (by linarith)

/-- [Every element of the space is the limit of a sequence of elements of the stages](goal). -/
lemma exists_tendsto (h : IsAlmostCoherent ι T) (a : A) :
    ∃ x : ∀ n, M n, Tendsto (fun n ↦ ι n (x n)) atTop (𝓝 a) := by
  have h1 (n : ℕ) :
      ∃ x : M n, dist a (ι n x) < infDist a (Set.range (ι n)) + 1 / ((n : ℝ) + 1) := by
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := (infDist_lt_iff (Set.range_nonempty (ι n))).mp
      (lt_add_of_pos_right (infDist a (Set.range (ι n)))
        (by positivity : 0 < 1 / ((n : ℝ) + 1)))
    exact ⟨x, hx⟩
  choose x hx using h1
  refine ⟨x, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  have h2 : Tendsto (fun n ↦ infDist a (Set.range (ι n))) atTop (𝓝 0) := by
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨b, hb, hab⟩ := Metric.mem_closure_iff.mp (h.dense a) ε hε
    obtain ⟨n, y, rfl⟩ := Set.mem_iUnion.mp hb
    refine ⟨n, fun m hm ↦ ?_⟩
    obtain ⟨z, hz, -⟩ := h.exists_later hm y
    rw [Real.dist_0_eq_abs, abs_of_nonneg infDist_nonneg]
    have h2 : ι n y ∈ Set.range (ι m) := ⟨z, hz⟩
    exact (infDist_le_dist_of_mem h2).trans_lt hab
  have h3 := h2.add tendsto_one_div_add_atTop_nhds_zero_nat
  rw [add_zero] at h3
  exact squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ by rw [dist_comm]; exact (hx n).le) h3

/-- **The limit map**: [for an almost coherent system](hyp:h) into a Banach space [there is a linear
contraction to which the maps converge along all convergent sequences](goal), and on the elements of
a stage it is close to the map of that stage. -/
theorem exists_limit [CompleteSpace D] (h : IsAlmostCoherent ι T) : ∃ Ψ : A →L[ℂ] D,
    (∀ a, ‖Ψ a‖ ≤ ‖a‖) ∧
    (∀ a, ∀ x : ∀ n, M n, Tendsto (fun n ↦ ι n (x n)) atTop (𝓝 a) →
      Tendsto (fun n ↦ T n (x n)) atTop (𝓝 (Ψ a))) ∧
    ∀ n x, ‖Ψ (ι n x) - T n x‖ ≤ 2 * (1 / 2 : ℝ) ^ n * ‖x‖ := by
  choose r hr using h.exists_tendsto
  choose Ψ hΨ using fun a ↦ cauchySeq_tendsto_of_complete (h.cauchySeq (hr a))
  have hlim (a : A) (x : ∀ n, M n) (hx : Tendsto (fun n ↦ ι n (x n)) atTop (𝓝 a)) :
      Tendsto (fun n ↦ T n (x n)) atTop (𝓝 (Ψ a)) := by
    have h1 : Tendsto (fun n ↦ T n (x n) - T n (r a n)) atTop (𝓝 0) := by
      have h2 := (hx.sub (hr a)).norm
      rw [sub_self, norm_zero] at h2
      refine squeeze_zero_norm (fun n ↦ ?_) h2
      rw [← map_sub, ← map_sub, h.isometry]
      exact h.contraction n _
    have h3 := h1.add (hΨ a)
    rw [zero_add] at h3
    exact h3.congr fun n ↦ sub_add_cancel _ _
  have hnorm (a : A) : ‖Ψ a‖ ≤ ‖a‖ :=
    le_of_tendsto_of_tendsto' (hΨ a).norm (hr a).norm fun n ↦ by
      rw [h.isometry]
      exact h.contraction n _
  let L : A →ₗ[ℂ] D :=
    { toFun := Ψ
      map_add' := fun a b ↦ by
        refine tendsto_nhds_unique (hlim (a + b) (fun n ↦ r a n + r b n) ?_) ?_
        · simp_rw [map_add]
          exact (hr a).add (hr b)
        · simp_rw [map_add]
          exact (hΨ a).add (hΨ b)
      map_smul' := fun c a ↦ by
        refine tendsto_nhds_unique (hlim (c • a) (fun n ↦ c • r a n) ?_) ?_
        · simp_rw [map_smul]
          exact (hr a).const_smul c
        · simp_rw [map_smul]
          exact (hΨ a).const_smul c }
  refine ⟨L.mkContinuous 1 fun a ↦ by rw [one_mul]; exact hnorm a, hnorm, hlim, fun n x ↦ ?_⟩
  change ‖Ψ (ι n x) - T n x‖ ≤ _
  refine le_of_tendsto_of_tendsto ((hΨ (ι n x)).sub_const (T n x)).norm
    (((hr (ι n x)).sub_const (ι n x)).norm.add_const (2 * (1 / 2 : ℝ) ^ n * ‖x‖)) ?_ |>.trans_eq
      (by rw [sub_self, norm_zero, zero_add])
  exact (eventually_ge_atTop n).mono fun m hm ↦ h.norm_sub_le_of_le hm x _

end IsAlmostCoherent

end Toolkit.Staging.NuclearCompressions
