module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.CompactHilbertCoordinates

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.BidualImages

open Set Filter Function
open scoped BigOperators Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A nuclear representation as a norm-convergent sum of rank-one operators
with summable products of the vector and functional norms. -/
def HasNuclearRepresentation (T : E →L[ℝ] RealSequenceHilbert) : Prop :=
  ∃ (f : ℕ → StrongDual ℝ E) (y : ℕ → RealSequenceHilbert),
    Summable (fun n ↦ ‖f n‖ * ‖y n‖) ∧
    HasSum (fun n ↦ (f n).smulRight (y n)) T

/-- The index `n : ℕ` stands for the manuscript's positive index `n + 1`. -/
noncomputable def nuclearCoordinateWeight (n : ℕ) : ℝ := ((1 : ℝ) / 2) ^ (n + 1)

theorem nuclearCoordinateWeight_pos (n : ℕ) : 0 < nuclearCoordinateWeight n := by
  unfold nuclearCoordinateWeight
  positivity

private theorem nuclearCoordinateWeight_le (n : ℕ) :
    nuclearCoordinateWeight n ≤ ((1 : ℝ) / 2) ^ n := by
  rw [nuclearCoordinateWeight, pow_succ]
  exact mul_le_of_le_one_right (by positivity) (by norm_num)

noncomputable def nuclearCoordinateVector (n : ℕ) : RealSequenceHilbert :=
  lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (nuclearCoordinateWeight n)

noncomputable def nuclearCoordinateEval (n : ℕ) : RealSequenceHilbert →L[ℝ] ℝ :=
  lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 n

private theorem norm_nuclearCoordinateVector (n : ℕ) :
    ‖nuclearCoordinateVector n‖ = nuclearCoordinateWeight n := by
  rw [nuclearCoordinateVector, lp.norm_single (by norm_num : (0 : ENNReal) < 2),
    Real.norm_of_nonneg (nuclearCoordinateWeight_pos n).le]

private theorem summable_nuclearCoordinateTerm (f : ℕ → StrongDual ℝ E)
    (hf : ∀ n, ‖f n‖ ≤ 1) : Summable (fun n ↦ (f n).smulRight (nuclearCoordinateVector n)) := by
  refine summable_geometric_two.of_norm_bounded fun n ↦ ?_
  apply ((f n).smulRight (nuclearCoordinateVector n)).opNorm_le_bound (by positivity)
  intro x
  change ‖f n x • nuclearCoordinateVector n‖ ≤ ((1 : ℝ) / 2) ^ n * ‖x‖
  rw [norm_smul, norm_nuclearCoordinateVector]
  have h : ‖f n x‖ ≤ ‖x‖ := ((f n).le_opNorm x).trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hf n) (norm_nonneg x))
  calc
    ‖f n x‖ * nuclearCoordinateWeight n ≤ ‖x‖ * (((1 : ℝ) / 2) ^ n) :=
      mul_le_mul h (nuclearCoordinateWeight_le n) (nuclearCoordinateWeight_pos n).le (norm_nonneg x)
    _ = _ := mul_comm _ _

noncomputable def geometricNuclearOperator (f : ℕ → StrongDual ℝ E) : E →L[ℝ] RealSequenceHilbert :=
  ∑' n, (f n).smulRight (nuclearCoordinateVector n)

theorem geometricNuclearOperator_hasSum (f : ℕ → StrongDual ℝ E)
    (hf : ∀ n, ‖f n‖ ≤ 1) :
    HasSum (fun n ↦ (f n).smulRight (nuclearCoordinateVector n)) (geometricNuclearOperator f) :=
  (summable_nuclearCoordinateTerm f hf).hasSum

theorem geometricNuclearOperator_hasNuclearRepresentation (f : ℕ → StrongDual ℝ E)
    (hf : ∀ n, ‖f n‖ ≤ 1) : HasNuclearRepresentation (geometricNuclearOperator f) := by
  refine ⟨f, nuclearCoordinateVector, ?_, geometricNuclearOperator_hasSum f hf⟩
  refine summable_geometric_two.of_nonneg_of_le (fun n ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun n ↦ ?_
  rw [norm_nuclearCoordinateVector]
  exact (mul_le_of_le_one_left (nuclearCoordinateWeight_pos n).le (hf n)).trans (nuclearCoordinateWeight_le n)

/-- The coordinate of the norm-convergent rank-one sum is the original
functional multiplied by the specified power of two. -/
theorem nuclearCoordinateEval_comp_geometricNuclearOperator (f : ℕ → StrongDual ℝ E)
    (hf : ∀ n, ‖f n‖ ≤ 1) (n : ℕ) :
    (nuclearCoordinateEval n).comp (geometricNuclearOperator f) = nuclearCoordinateWeight n • f n := by
  change (ContinuousLinearMap.compL ℝ E RealSequenceHilbert ℝ (nuclearCoordinateEval n))
      (∑' m, (f m).smulRight (nuclearCoordinateVector m)) = _
  rw [ContinuousLinearMap.map_tsum _ (summable_nuclearCoordinateTerm f hf), tsum_eq_single n]
  · ext x
    change (nuclearCoordinateEval n) (f n x • nuclearCoordinateVector n) = nuclearCoordinateWeight n * f n x
    rw [map_smul, smul_eq_mul, mul_comm]
    change lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (nuclearCoordinateWeight n) n * f n x = _
    rw [lp.coeFn_single, Pi.single_eq_same]
  · intro m hm
    ext x
    change (nuclearCoordinateEval n) (f m x • nuclearCoordinateVector m) = 0
    have hz : nuclearCoordinateEval n (nuclearCoordinateVector m) = 0 := by
      change lp.single (E := fun _ : ℕ ↦ ℝ) 2 m (nuclearCoordinateWeight m) n = 0
      rw [lp.coeFn_single, Pi.single_eq_of_ne hm.symm]
    rw [map_smul, hz, smul_zero]

theorem geometricNuclearOperator_isCompactOperator (f : ℕ → StrongDual ℝ E)
    (hf : ∀ n, ‖f n‖ ≤ 1) : IsCompactOperator (geometricNuclearOperator f) := by
  apply isCompactOperator_of_tendsto (summable_nuclearCoordinateTerm f hf).hasSum
  apply Eventually.of_forall
  intro s
  change (∑ n ∈ s, (f n).smulRight (nuclearCoordinateVector n)) ∈
    compactOperator (RingHom.id ℝ) E RealSequenceHilbert
  apply Submodule.sum_mem
  intro n _
  exact (isCompactOperator_of_locallyCompactSpace_dom (f n)).clm_comp
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (nuclearCoordinateVector n))

end Papers.ComplexityPolishSubgroups20261115.BidualImages
