module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.S3WeightedLength
public import Papers.ComplexityPolishSubgroups20261115.Helpers.NonarchSequence
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Homeomorph.Lemmas

@[expose] public section

set_option autoImplicit false

namespace Papers.ComplexityPolishSubgroups20261115.S3VariationExample

open Filter Set Topology TopologicalSpace SequenceGroups
open scoped BigOperators

noncomputable section

scoped instance coordinateTopology : TopologicalSpace S3 := ⊥
scoped instance coordinateDiscrete : DiscreteTopology S3 := discreteTopology_bot _
scoped instance coordinateTopologicalGroup : IsTopologicalGroup S3 where
  continuous_mul := continuous_of_discreteTopology
  continuous_inv := continuous_of_discreteTopology

/-- The actual product of the finite symmetric groups, rather than a sum or a subgroup. -/
abbrev G := ℕ → S3

theorem compact_G : CompactSpace G := inferInstance

theorem summable_delta : Summable delta := by
  have h := (hasSum_geometric_of_lt_one (r := (1 : ℝ) / 2) (by norm_num) (by norm_num)).summable
  have he : delta = fun i : ℕ ↦ ((1 : ℝ) / 2) * ((1 : ℝ) / 2) ^ i := by
    funext i
    rw [delta, pow_succ']
  rw [he]
  exact h.mul_left ((1 : ℝ) / 2)

theorem tsum_delta : ∑' i, delta i = 1 := by
  simp only [delta, pow_succ', tsum_mul_left]
  rw [(hasSum_geometric_of_lt_one (r := (1 : ℝ) / 2) (by norm_num) (by norm_num)).tsum_eq]
  norm_num

theorem tsum_delta_tail (n : ℕ) : ∑' i : ℕ, delta (i + n) = ((1 : ℝ) / 2) ^ n := by
  have h : (fun i : ℕ ↦ delta (i + n)) = fun i : ℕ ↦ ((1 : ℝ) / 2) ^ n * delta i := by
    funext i
    rw [delta, delta, show i + n + 1 = n + (i + 1) by omega, pow_add]
  rw [h, tsum_mul_left, tsum_delta, mul_one]

theorem summable_coordinate_length (g : G) : Summable fun i ↦ ell i (g i) :=
  (summable_delta.mul_left 3).of_nonneg_of_le (fun i ↦ ell_nonneg i (g i))
    (fun i ↦ ell_le_three_delta i (g i))

/-- The manuscript's length, the sum of the actual weighted coordinate lengths. -/
def length (g : G) : ℝ := ∑' i, ell i (g i)

theorem length_nonneg (g : G) : 0 ≤ length g := tsum_nonneg fun i ↦ ell_nonneg i (g i)

@[simp] theorem length_one : length 1 = 0 := by simp [length]

theorem length_mul_le (g h : G) : length (g * h) ≤ length g + length h := by
  rw [length, length, length, ← (summable_coordinate_length g).tsum_add
    (summable_coordinate_length h)]
  exact (summable_coordinate_length (g * h)).tsum_le_tsum (fun i ↦ ell_mul_le i (g i) (h i))
    ((summable_coordinate_length g).add (summable_coordinate_length h))

@[simp] theorem length_inv (g : G) : length g⁻¹ = length g := by
  simp [length, ell_inv]

theorem coordinate_length_le (g : G) (i : ℕ) : ell i (g i) ≤ length g :=
  (summable_coordinate_length g).le_tsum i (fun j _ ↦ ell_nonneg j (g j))

theorem eq_one_of_length_eq_zero (g : G) (hg : length g = 0) : g = 1 := by
  funext i
  by_contra hi
  exact (epsilon_pos i).not_ge (hg ▸ (epsilon_le_ell_of_ne_one i hi).trans (coordinate_length_le g i))

def productGroupNorm : GroupNorm G where
  toFun := length
  map_one' := length_one
  mul_le' := length_mul_le
  inv' := length_inv
  eq_one_of_map_eq_zero' := eq_one_of_length_eq_zero

theorem length_mulSingle (i : ℕ) (g : S3) : length (Pi.mulSingle i g : G) = ell i g := by
  rw [length, tsum_eq_single i]
  · rw [Pi.mulSingle_eq_same]
  · intro j hj
    rw [Pi.mulSingle_eq_of_ne hj, ell_one]

theorem length_le_tail (g : G) (n : ℕ) (hg : ∀ i < n, g i = 1) :
    length g ≤ 3 * ((1 : ℝ) / 2) ^ n := by
  have hSum : ∑ i ∈ Finset.range n, ell i (g i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [hg i (Finset.mem_range.mp hi), ell_one]
  rw [length, ← (summable_coordinate_length g).sum_add_tsum_nat_add n, hSum, zero_add,
    ← tsum_delta_tail n, ← tsum_mul_left]
  apply ((summable_nat_add_iff n).mpr (summable_coordinate_length g)).tsum_le_tsum
  · intro i
    exact ell_le_three_delta (i + n) (g (i + n))
  · exact ((summable_nat_add_iff n).mpr summable_delta).mul_left 3

/-- The metric from this very length is left invariant. -/
@[instance_reducible] def lengthMetric : MetricSpace G where
  dist x y := length (x⁻¹ * y)
  dist_self x := by rw [inv_mul_cancel, length_one]
  dist_comm x y := by rw [← length_inv (x⁻¹ * y), mul_inv_rev, inv_inv]
  dist_triangle x y z := by
    have h := length_mul_le (x⁻¹ * y) (y⁻¹ * z)
    rwa [mul_assoc, mul_inv_cancel_left] at h
  eq_of_dist_eq_zero {x y} h := inv_mul_eq_one.1 (eq_one_of_length_eq_zero _ h)

theorem continuous_product_to_length :
    @Continuous G G inferInstance lengthMetric.toUniformSpace.toTopologicalSpace id := by
  apply @Metric.continuous_iff' G G lengthMetric.toPseudoMetricSpace inferInstance id |>.mpr
  intro x ε hε
  have hPow : Tendsto (fun n : ℕ ↦ (3 : ℝ) * ((1 : ℝ) / 2) ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 : ℝ) / 2) (by norm_num) (by norm_num)).const_mul 3
  obtain ⟨n, hn⟩ := (hPow.eventually (eventually_lt_nhds hε)).exists
  have hFinite : ∀ᶠ y in 𝓝 x, ∀ i : Fin n, y i = x i := by
    apply Filter.eventually_all.mpr
    intro i
    have hi : ({(x i)} : Set S3) ∈ 𝓝 (x i) := (isOpen_discrete _).mem_nhds rfl
    exact (continuous_apply (i : ℕ)).continuousAt hi
  filter_upwards [hFinite] with y hy
  change length (y⁻¹ * x) < ε
  apply (length_le_tail (y⁻¹ * x) n ?_).trans_lt hn
  intro i hi
  change (y i)⁻¹ * x i = 1
  rw [hy ⟨i, hi⟩, inv_mul_cancel]

theorem lengthMetric_topology : lengthMetric.toUniformSpace.toTopologicalSpace =
    (inferInstance : TopologicalSpace G) := by
  let t : TopologicalSpace G := inferInstance
  let u := lengthMetric.toUniformSpace.toTopologicalSpace
  have hT : @T2Space G u := by
    let : MetricSpace G := lengthMetric
    let : TopologicalSpace G := u
    infer_instance
  have hBack : @Continuous G G u t id :=
    @Continuous.continuous_symm_of_equiv_compact_to_t2 G G t u compact_G hT
      (Equiv.refl G) continuous_product_to_length
  apply le_antisymm
  · simpa only [induced_id] using hBack.le_induced
  · simpa only [induced_id] using continuous_product_to_length.le_induced

theorem lengthMetric_complete : @CompleteSpace G lengthMetric.toUniformSpace := by
  have hCompact : @CompactSpace G lengthMetric.toUniformSpace.toTopologicalSpace :=
    lengthMetric_topology.symm ▸ compact_G
  exact @complete_of_compact G lengthMetric.toUniformSpace hCompact

end

end Papers.ComplexityPolishSubgroups20261115.S3VariationExample
