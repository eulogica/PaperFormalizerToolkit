module

public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Topology.Algebra.Module.Basic

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.BanachRealizations

open Set Filter Topology TopologicalSpace
open scoped BigOperators ZeroAtInfty

noncomputable section

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Evaluation in the literal sup-norm space of vanishing sequences. -/
def c0TargetEval (n : ℕ) : C₀(ℕ, Z) →ₗ[ℝ] Z where
  toFun f := f n
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def c0TargetSingleLinear (n : ℕ) : Z →ₗ[ℝ] C₀(ℕ, Z) where
  toFun z :=
    { toFun := fun j ↦ if j = n then z else 0
      continuous_toFun := continuous_of_discreteTopology
      zero_at_infty' := by
        rw [Filter.cocompact_eq_cofinite, Nat.cofinite_eq_atTop]
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_gt_atTop n] with j hj
        simp [ne_of_gt hj] }
  map_add' x y := by
    ext i
    by_cases h : i = n <;> simp [h]
  map_smul' r z := by
    ext i
    by_cases h : i = n <;> simp [h]

/-- The function supported at one coordinate, as a bounded linear embedding
into the actual `c₀` norm. -/
def c0TargetSingle (n : ℕ) : Z →L[ℝ] C₀(ℕ, Z) :=
  (c0TargetSingleLinear n).mkContinuous 1 fun z ↦ by
    rw [one_mul]
    apply (BoundedContinuousFunction.norm_le (f := (c0TargetSingleLinear n z).toBCF)
      (norm_nonneg z)).mpr
    intro i
    change ‖if i = n then z else 0‖ ≤ ‖z‖
    split <;> simp

@[simp] theorem c0TargetSingle_apply (n : ℕ) (z : Z) (j : ℕ) :
    c0TargetSingle n z j = if j = n then z else 0 := rfl

/-- The ordinary finite-coordinate partial sum. -/
def c0TargetTruncation (n : ℕ) (f : C₀(ℕ, Z)) : C₀(ℕ, Z) :=
  ∑ j ∈ Finset.range n, c0TargetSingle j (f j)

theorem c0TargetTruncation_apply (n : ℕ) (f : C₀(ℕ, Z)) (j : ℕ) :
    c0TargetTruncation n f j = if j < n then f j else 0 := by
  change c0TargetEval j (∑ i ∈ Finset.range n, c0TargetSingle i (f i)) = _
  rw [map_sum]
  by_cases hj : j < n
  · rw [if_pos hj, Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj)]
    · change c0TargetSingle j (f j) j = _
      simp
    · intro i hi hne
      change c0TargetSingle i (f i) j = 0
      simp [hne.symm]
  · rw [if_neg hj]
    apply Finset.sum_eq_zero
    intro i hi
    change c0TargetSingle i (f i) j = 0
    have hne : j ≠ i := by
      rintro rfl
      exact hj (Finset.mem_range.mp hi)
    simp [hne]

/-- Vanishing at infinity makes the ordinary coordinate truncations converge
uniformly in the same sup-norm space. -/
theorem tendsto_c0TargetTruncation (f : C₀(ℕ, Z)) :
    Tendsto (fun n ↦ c0TargetTruncation n f) atTop (𝓝 f) := by
  have hTail := zero_at_infty f
  rw [Filter.cocompact_eq_cofinite, Nat.cofinite_eq_atTop] at hTail
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hTail (ε / 2) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply (BoundedContinuousFunction.norm_le (f := (c0TargetTruncation n f - f).toBCF)
    (by positivity)).mpr
  intro j
  change ‖c0TargetTruncation n f j - f j‖ ≤ ε / 2
  rw [c0TargetTruncation_apply]
  by_cases hj : j < n
  · rw [if_pos hj, sub_self, norm_zero]
    positivity
  · rw [if_neg hj, zero_sub, norm_neg]
    have hSmall : ‖f j‖ < ε / 2 := by
      simpa only [dist_zero_right] using hN j (hn.trans (Nat.le_of_not_gt hj))
    exact hSmall.le

omit [NormedSpace ℝ Z] in
theorem completeSpace_c0Target [CompleteSpace Z] : CompleteSpace C₀(ℕ, Z) := inferInstance

/-- Images of a countable dense set in each coordinate span a dense subspace
of the actual sup-norm space. -/
theorem separableSpace_c0Target [SeparableSpace Z] : SeparableSpace C₀(ℕ, Z) := by
  classical
  let d (k : ℕ × ℕ) : C₀(ℕ, Z) := c0TargetSingle k.1 (denseSeq Z k.2)
  let L := Submodule.span ℝ (range d)
  let V := L.topologicalClosure
  have hVClosed : IsClosed (V : Set C₀(ℕ, Z)) := L.isClosed_topologicalClosure
  have hSingle (n : ℕ) (z : Z) : c0TargetSingle n z ∈ V := by
    let S := (c0TargetSingle n) ⁻¹' (V : Set C₀(ℕ, Z))
    have hS : IsClosed S := hVClosed.preimage (c0TargetSingle n).continuous
    have hDense : range (denseSeq Z) ⊆ S := by
      rintro _ ⟨k, rfl⟩
      exact L.le_topologicalClosure (Submodule.subset_span (mem_range_self (f := d) (n, k)))
    exact closure_minimal hDense hS (denseRange_denseSeq Z z)
  have hV : (V : Set C₀(ℕ, Z)) = univ := by
    apply eq_univ_iff_forall.mpr
    intro f
    apply hVClosed.mem_of_tendsto (tendsto_c0TargetTruncation f)
    exact Eventually.of_forall fun n ↦ V.sum_mem fun j _ ↦ hSingle j (f j)
  have hSep : IsSeparable (V : Set C₀(ℕ, Z)) :=
    (countable_range d).isSeparable.span.closure
  rw [hV] at hSep
  exact isSeparable_univ_iff.mp hSep

theorem linearIndependent_c0TargetSingle {z : Z} (hz : z ≠ 0) :
    LinearIndependent ℝ (fun n ↦ c0TargetSingle n z) := by
  classical
  refine linearIndependent_iff'.mpr fun s r heq n hn ↦ ?_
  have he := congrArg (c0TargetEval (Z := Z) n) heq
  simp only [map_sum, map_smul, map_zero] at he
  rw [Finset.sum_eq_single_of_mem n hn] at he
  · change r n • c0TargetSingle n z n = 0 at he
    simp only [c0TargetSingle_apply, smul_eq_zero] at he
    exact he.resolve_right hz
  · intro i hi hne
    change r i • c0TargetSingle i z n = 0
    simp [hne.symm]

/-- A fixed nonzero vector in each single coordinate gives infinitely many
linearly independent vectors. -/
theorem c0Target_not_finiteDimensional [Nontrivial Z] :
    ¬ FiniteDimensional ℝ C₀(ℕ, Z) := by
  intro hFin
  obtain ⟨z, hz⟩ := exists_ne (0 : Z)
  let : Finite ℕ := (linearIndependent_c0TargetSingle hz).finite
  exact not_finite ℕ

end

end Papers.ComplexityPolishSubgroups20261115.BanachRealizations
