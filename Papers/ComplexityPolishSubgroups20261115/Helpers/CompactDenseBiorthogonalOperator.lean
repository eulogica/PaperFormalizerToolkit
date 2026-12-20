module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.CountableBiorthogonalFamily
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Module

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.CompactDenseEmbedding

open Filter Function Set TopologicalSpace
open scoped Topology

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace BiorthogonalFamily

variable (A : BiorthogonalFamily E) (B : BiorthogonalFamily F)

/-- A positive rescaling that bounds each rank-one summand by a geometric term. -/
def weight (n : ℕ) : ℝ :=
  ((1 : ℝ) / 2) ^ n / (1 + ‖A.dual n‖ * ‖B.vector n‖)

theorem weight_pos (n : ℕ) : 0 < A.weight B n := by
  unfold weight
  positivity

def term (n : ℕ) : E →L[ℝ] F :=
  A.weight B n • (A.dual n).smulRight (B.vector n)

theorem norm_term_le (n : ℕ) : ‖A.term B n‖ ≤ ((1 : ℝ) / 2) ^ n := by
  apply (A.term B n).opNorm_le_bound (by positivity)
  intro x
  change ‖A.weight B n • ((A.dual n) x • B.vector n)‖ ≤ _
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (A.weight_pos B n).le]
  have hWeight : A.weight B n * (‖A.dual n‖ * ‖B.vector n‖) ≤ ((1 : ℝ) / 2) ^ n := by
    rw [weight, div_mul_eq_mul_div]
    exact (div_le_iff₀ (by positivity)).mpr
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity))
  calc
    A.weight B n * (‖(A.dual n) x‖ * ‖B.vector n‖)
        ≤ A.weight B n * ((‖A.dual n‖ * ‖x‖) * ‖B.vector n‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        ((A.dual n).le_opNorm x) (norm_nonneg _)) (A.weight_pos B n).le
    _ = (A.weight B n * (‖A.dual n‖ * ‖B.vector n‖)) * ‖x‖ := by ring
    _ ≤ ((1 : ℝ) / 2) ^ n * ‖x‖ := mul_le_mul_of_nonneg_right hWeight (norm_nonneg _)

variable [CompleteSpace F]

/-- The norm-convergent rank-one series mapping the first biorthogonal family
to nonzero scalar multiples of the second. -/
def operator : E →L[ℝ] F := ∑' n, A.term B n

theorem summable_term : Summable (A.term B) :=
  summable_geometric_two.of_norm_bounded (A.norm_term_le B)

theorem operator_compact : IsCompactOperator (A.operator B) := by
  apply isCompactOperator_of_tendsto (A.summable_term B).hasSum
  apply Eventually.of_forall
  intro s
  change (∑ n ∈ s, A.term B n) ∈ compactOperator (RingHom.id ℝ) E F
  apply Submodule.sum_mem
  intro n _
  change IsCompactOperator (A.weight B n • (A.dual n).smulRight (B.vector n))
  exact ((isCompactOperator_of_locallyCompactSpace_dom (A.dual n)).clm_comp
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (B.vector n))).smul _

/-- Testing against the target coordinate family recovers the weighted input coordinate. -/
theorem operator_dual (n : ℕ) (x : E) :
    B.dual n (A.operator B x) = A.weight B n * A.dual n x := by
  let v : (E →L[ℝ] F) →L[ℝ] ℝ := (B.dual n).comp (ContinuousLinearMap.apply ℝ F x)
  change v (A.operator B) = _
  rw [operator, ContinuousLinearMap.map_tsum v (A.summable_term B), tsum_eq_single n]
  · change B.dual n (A.weight B n • (A.dual n x • B.vector n)) = _
    simp [map_smul, B.ortho, smul_eq_mul]
  · intro j hj
    change B.dual n (A.weight B j • (A.dual j x • B.vector j)) = 0
    rw [map_smul, map_smul, B.ortho, if_neg hj.symm, smul_zero, smul_zero]

theorem operator_vector (n : ℕ) :
    A.operator B (A.vector n) = A.weight B n • B.vector n := by
  let v : (E →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F (A.vector n)
  change v (A.operator B) = _
  rw [operator, ContinuousLinearMap.map_tsum v (A.summable_term B), tsum_eq_single n]
  · change A.weight B n • (A.dual n (A.vector n) • B.vector n) = _
    rw [A.ortho, if_pos rfl, one_smul]
  · intro j hj
    change A.weight B j • (A.dual j (A.vector n) • B.vector j) = 0
    rw [A.ortho, if_neg hj, zero_smul, smul_zero]

theorem operator_injective : Injective (A.operator B) := by
  intro x y hxy
  apply sub_eq_zero.mp
  apply A.total
  intro n
  have hz : A.operator B (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  have h := A.operator_dual B n (x - y)
  rw [hz, map_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (A.weight_pos B n).ne'

theorem operator_denseRange : DenseRange (A.operator B) := by
  change Dense ((A.operator B).toLinearMap.range : Set F)
  apply B.fundamental.mono
  apply Submodule.span_le.mpr
  rintro _ ⟨n, rfl⟩
  refine ⟨(A.weight B n)⁻¹ • A.vector n, ?_⟩
  change A.operator B ((A.weight B n)⁻¹ • A.vector n) = _
  rw [map_smul, A.operator_vector B, smul_smul, inv_mul_cancel₀ (A.weight_pos B n).ne', one_smul]

end BiorthogonalFamily

/-- The compact dense injection used in the fixed Banach target corollary.
The construction uses only the locally proved biorthogonal extension argument. -/
theorem exists_compact_injective_denseRange [SeparableSpace E] [SeparableSpace F] [CompleteSpace F]
    (hE : ¬ FiniteDimensional ℝ E) (hF : ¬ FiniteDimensional ℝ F) :
    ∃ T : E →L[ℝ] F, IsCompactOperator T ∧ Injective T ∧ DenseRange T := by
  obtain ⟨A⟩ := FiniteBiorthogonal.nonempty_biorthogonalFamily hE
  obtain ⟨B⟩ := FiniteBiorthogonal.nonempty_biorthogonalFamily hF
  exact ⟨A.operator B, A.operator_compact B, A.operator_injective B, A.operator_denseRange B⟩

end

end Papers.ComplexityPolishSubgroups20261115.CompactDenseEmbedding
