module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.S3VariationIncrements
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace Papers.ComplexityPolishSubgroups20261115.S3VariationExample

open Filter Topology
open scoped ENNReal BigOperators

noncomputable section

theorem sum_two_boundaries (m : ℕ) (c d : ℝ) :
    (∑ k : Fin (m + 2), if k.val = 0 ∨ k.val + 1 = m + 2 then c else d) =
      2 * c + (m : ℝ) * d := by
  let f (k : Fin (m + 2)) : ℝ := if k.val = 0 ∨ k.val + 1 = m + 2 then c else d
  change (∑ k, f k) = _
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have hZero : f 0 = c := by simp [f]
  have hLast : f (Fin.last m).succ = c := by simp [f]
  have hInner : (∑ k : Fin m, f k.castSucc.succ) = (m : ℝ) * d := by
    calc
      (∑ k : Fin m, f k.castSucc.succ) = ∑ _ : Fin m, d := by
        apply Finset.sum_congr rfl
        intro k _
        have hk := k.isLt
        change (if k.val + 1 = 0 ∨ k.val + 1 + 1 = m + 2 then c else d) = d
        rw [if_neg (by omega)]
      _ = _ := by simp [nsmul_eq_mul]
  rw [hZero, hLast, hInner]
  ring

theorem x_block_sum (i : ℕ) :
    (∑' k : Fin (width i), variationTerm xSeq (encode ⟨i, k⟩)) =
      (transitions i : ℝ) * epsilon i := by
  have h := sum_two_boundaries (transitions i) 0 (epsilon i)
  simp only [mul_zero, zero_add] at h
  rw [← h, tsum_fintype]
  apply Finset.sum_congr rfl
  intro k _
  change variationTerm xSeq (encode ⟨i, k⟩) =
    if k.val = 0 ∨ k.val + 1 = width i then 0 else epsilon i
  exact x_variationTerm_encode i k

theorem y_block_sum (i : ℕ) :
    (∑' k : Fin (width i), variationTerm ySeq (encode ⟨i, k⟩)) = 2 * delta i := by
  have h := sum_two_boundaries (transitions i) (delta i) 0
  simp only [mul_zero, add_zero] at h
  rw [← h, tsum_fintype]
  apply Finset.sum_congr rfl
  intro k _
  change variationTerm ySeq (encode ⟨i, k⟩) =
    if k.val = 0 ∨ k.val + 1 = width i then delta i else 0
  exact y_variationTerm_encode i k

theorem product_block_sum_lower (i : ℕ) :
    (transitions i : ℝ) * delta i ≤
      ∑' k : Fin (width i), variationTerm (xSeq * ySeq) (encode ⟨i, k⟩) := by
  rw [tsum_fintype]
  have h := sum_two_boundaries (transitions i) 0 (delta i)
  simp only [mul_zero, zero_add] at h
  rw [← h]
  apply Finset.sum_le_sum
  intro k _
  change (if k.val = 0 ∨ k.val + 1 = width i then 0 else delta i) ≤ _
  split_ifs with hk
  · exact length_nonneg _
  · push Not at hk
    exact product_variationTerm_internal i k (Nat.pos_of_ne_zero hk.1)
      (lt_of_le_of_ne k.isLt hk.2)

theorem transitions_mul_delta (i : ℕ) : (transitions i : ℝ) * delta i = 2 := by
  rw [transitions, delta, Nat.cast_pow, Nat.cast_ofNat, show i + 2 = (i + 1) + 1 by rfl, pow_succ',
    mul_assoc, ← mul_pow]
  norm_num

theorem transitions_mul_epsilon (i : ℕ) :
    (transitions i : ℝ) * epsilon i = 2 * ((1 : ℝ) / 4) ^ (i + 1) := by
  have he : epsilon i = delta i * ((1 : ℝ) / 4) ^ (i + 1) := by
    unfold epsilon delta
    rw [show 3 * (i + 1) = (i + 1) + 2 * (i + 1) by omega, pow_add, pow_mul]
    norm_num
  rw [he, ← mul_assoc, transitions_mul_delta]

theorem summable_transition_epsilon : Summable (fun i ↦ (transitions i : ℝ) * epsilon i) := by
  have h := (hasSum_geometric_of_lt_one (r := (1 : ℝ) / 4) (by norm_num) (by norm_num)).summable
  have he : (fun i ↦ (transitions i : ℝ) * epsilon i) =
      fun i : ℕ ↦ (2 * ((1 : ℝ) / 4)) * ((1 : ℝ) / 4) ^ i := by
    funext i
    rw [transitions_mul_epsilon, pow_succ', mul_assoc]
  rw [he]
  exact h.mul_left _

theorem summable_of_blocks (u : ℕ → G)
    (h : Summable fun i ↦ ∑' k : Fin (width i), variationTerm u (encode ⟨i, k⟩)) :
    Summable (variationTerm u) := by
  apply stepEquiv.summable_iff.mp
  exact (summable_sigma_of_nonneg (fun s : Step ↦ length_nonneg
    ((u (encode s))⁻¹ * u (encode s + 1)))).mpr
      ⟨fun _ ↦ (hasSum_fintype _).summable, h⟩

theorem x_variation_summable : Summable (variationTerm xSeq) :=
  summable_of_blocks xSeq (by simpa only [x_block_sum] using summable_transition_epsilon)

theorem y_variation_summable : Summable (variationTerm ySeq) :=
  summable_of_blocks ySeq (by simpa only [y_block_sum] using summable_delta.mul_left 2)

theorem x_variation_sum :
    (∑' n, variationTerm xSeq n) = ∑' i, (transitions i : ℝ) * epsilon i := by
  rw [← stepEquiv.tsum_eq]
  have h := (stepEquiv.summable_iff).mpr x_variation_summable
  change (∑' s : Step, (variationTerm xSeq ∘ stepEquiv) s) = _
  rw [h.tsum_sigma]
  exact tsum_congr x_block_sum

theorem y_variation_sum :
    (∑' n, variationTerm ySeq n) = ∑' i, 2 * delta i := by
  rw [← stepEquiv.tsum_eq]
  have h := (stepEquiv.summable_iff).mpr y_variation_summable
  change (∑' s : Step, (variationTerm ySeq ∘ stepEquiv) s) = _
  rw [h.tsum_sigma]
  exact tsum_congr y_block_sum

/-- Unlike a real-valued `tsum` taken outside its summable domain, this extended
sum records an infinite total variation literally as `⊤`. -/
def totalVariation (u : ℕ → G) : ℝ≥0∞ := ∑' n, ENNReal.ofReal (variationTerm u n)

theorem x_totalVariation_finite : totalVariation xSeq < ⊤ := x_variation_summable.tsum_ofReal_lt_top
theorem y_totalVariation_finite : totalVariation ySeq < ⊤ := y_variation_summable.tsum_ofReal_lt_top

theorem product_tendsto : Tendsto (xSeq * ySeq) atTop (𝓝 1) := by
  change Tendsto (fun n ↦ xSeq n * ySeq n) atTop (𝓝 1)
  simpa only [one_mul] using xSeq_tendsto.mul ySeq_tendsto

theorem product_totalVariation_infinite : totalVariation (xSeq * ySeq) = ⊤ := by
  unfold totalVariation
  rw [← stepEquiv.tsum_eq, ENNReal.tsum_sigma']
  have hBlock (i : ℕ) : ENNReal.ofReal 2 ≤
      ∑' k : Fin (width i), ENNReal.ofReal (variationTerm (xSeq * ySeq) (encode ⟨i, k⟩)) := by
    let f (k : Fin (width i)) : ℝ := variationTerm (xSeq * ySeq) (encode ⟨i, k⟩)
    have hf (k : Fin (width i)) : 0 ≤ f k := length_nonneg _
    have hEq := ENNReal.ofReal_tsum_of_nonneg hf (hasSum_fintype f).summable
    change ENNReal.ofReal 2 ≤ ∑' k, ENNReal.ofReal (f k)
    rw [← hEq]
    have h := product_block_sum_lower i
    rw [transitions_mul_delta] at h
    exact ENNReal.ofReal_le_ofReal h
  apply top_unique
  calc
    ⊤ = ∑' _ : ℕ, ENNReal.ofReal (2 : ℝ) :=
      (ENNReal.tsum_const_eq_top_of_ne_zero (by norm_num)).symm
    _ ≤ _ := ENNReal.tsum_le_tsum hBlock

/-- Example 9.10 with the manuscript's actual symmetric groups, word lengths,
compatible complete metric, and consecutive variation blocks. -/
theorem nonabelian_variation_counterexample :
    CompactSpace G ∧ lengthMetric.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace G) ∧
    @CompleteSpace G lengthMetric.toUniformSpace ∧
    (∀ x y : G, @dist G lengthMetric.toDist x y = length (x⁻¹ * y)) ∧
    Tendsto xSeq atTop (𝓝 1) ∧ Tendsto ySeq atTop (𝓝 1) ∧ Tendsto (xSeq * ySeq) atTop (𝓝 1) ∧
    (∑' n, variationTerm xSeq n) = (∑' i, (transitions i : ℝ) * epsilon i) ∧
    (∑' n, variationTerm ySeq n) = (∑' i, 2 * delta i) ∧
    totalVariation xSeq < ⊤ ∧ totalVariation ySeq < ⊤ ∧ totalVariation (xSeq * ySeq) = ⊤ :=
  ⟨compact_G, lengthMetric_topology, lengthMetric_complete, fun _ _ ↦ rfl,
    xSeq_tendsto, ySeq_tendsto, product_tendsto, x_variation_sum, y_variation_sum, x_totalVariation_finite,
    y_totalVariation_finite, product_totalVariation_infinite⟩

end

end Papers.ComplexityPolishSubgroups20261115.S3VariationExample
