module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.DiscreteC0Insertion
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.SaintRaymondRealizations

open Filter Function Set Topology
open scoped ZeroAtInfty

noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {I : ℕ → Type*}

/-- The literal disjoint block coordinates, ordinary scalar coordinates,
and one distinguished scalar coordinate at infinity. The scalar indices
are shifted from the positive integers of the source to `ℕ`. -/
abbrev RecursiveCoordinates (I : ℕ → Type*) := (Σ n, I n) ⊕ (ℕ ⊕ PUnit.{1})

def blockCoordinate (n : ℕ) : I n ↪ RecursiveCoordinates I :=
  ⟨fun i ↦ Sum.inl ⟨n, i⟩, fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).2⟩

def scalarCoordinate (n : ℕ) : RecursiveCoordinates I := Sum.inr (Sum.inl n)

def infinityCoordinate : RecursiveCoordinates I := Sum.inr (Sum.inr PUnit.unit)

def coordinateEval {J : Type*} [TopologicalSpace J] (j : J) : C₀(J, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun f ↦ by
      rw [one_mul]
      exact f.toBCF.norm_coe_le_norm j)

@[simp] theorem coordinateEval_apply {J : Type*} [TopologicalSpace J] (j : J) (f : C₀(J, ℝ)) :
    coordinateEval j f = f j := rfl

private theorem blockCoordinate_notMem_range {j n : ℕ} (h : j ≠ n) (i : I n) :
    blockCoordinate n i ∉ range (blockCoordinate j) := by
  rintro ⟨k, hk⟩
  exact h (Sigma.mk.inj_iff.mp (Sum.inl.inj hk)).1

private theorem scalarCoordinate_notMem_range (j n : ℕ) :
    scalarCoordinate n ∉ range (blockCoordinate (I := I) j) := by
  rintro ⟨i, hi⟩
  cases hi

private theorem infinityCoordinate_notMem_range (j : ℕ) :
    infinityCoordinate (I := I) ∉ range (blockCoordinate (I := I) j) := by
  rintro ⟨i, hi⟩
  cases hi

variable [∀ n, TopologicalSpace (I n)] [∀ n, DiscreteTopology (I n)]
  (A : (n : ℕ) → X →L[ℝ] C₀(I n, ℝ)) (s : ℕ → X →L[ℝ] ℝ)

def recursiveOperatorTerm (n : ℕ) : X →L[ℝ] C₀(RecursiveCoordinates I, ℝ) :=
  (insertCoordinatesCLM (blockCoordinate n)).comp (A n) +
    (insertScalar (scalarCoordinate n)).comp (s n)

def truncateRecursiveOperator (N : ℕ) : X →L[ℝ] C₀(RecursiveCoordinates I, ℝ) :=
  ∑ n ∈ Finset.range N, recursiveOperatorTerm A s n

private theorem recursiveOperatorTerm_apply_block (j n : ℕ) (i : I n) (x : X) :
    recursiveOperatorTerm A s j x (blockCoordinate n i) = if j = n then A n x i else 0 := by
  change insertCoordinatesCLM (blockCoordinate j) (A j x) (blockCoordinate n i) +
    insertScalar (scalarCoordinate j) (s j x) (blockCoordinate n i) = _
  rw [insertScalar_apply_ne (by intro h; cases h), add_zero]
  by_cases h : j = n
  · subst j
    simp
  · rw [insertCoordinatesCLM_apply_of_notMem _ _ (blockCoordinate_notMem_range h i), if_neg h]

private theorem recursiveOperatorTerm_apply_scalar (j n : ℕ) (x : X) :
    recursiveOperatorTerm A s j x (scalarCoordinate n) = if j = n then s n x else 0 := by
  change insertCoordinatesCLM (blockCoordinate j) (A j x) (scalarCoordinate n) +
    insertScalar (scalarCoordinate j) (s j x) (scalarCoordinate n) = _
  rw [insertCoordinatesCLM_apply_of_notMem _ _ (scalarCoordinate_notMem_range j n), zero_add]
  by_cases h : j = n
  · subst j
    simp
  · rw [insertScalar_apply_ne (by simpa [scalarCoordinate] using Ne.symm h), if_neg h]

private theorem recursiveOperatorTerm_apply_infinity (j : ℕ) (x : X) :
    recursiveOperatorTerm A s j x infinityCoordinate = 0 := by
  change insertCoordinatesCLM (blockCoordinate j) (A j x) infinityCoordinate +
    insertScalar (scalarCoordinate j) (s j x) infinityCoordinate = _
  rw [insertCoordinatesCLM_apply_of_notMem _ _ (infinityCoordinate_notMem_range j),
    insertScalar_apply_ne (by simp [scalarCoordinate, infinityCoordinate]), zero_add]

theorem truncateRecursiveOperator_apply_block (N n : ℕ) (i : I n) (x : X) :
    truncateRecursiveOperator A s N x (blockCoordinate n i) = if n < N then A n x i else 0 := by
  change coordinateEval _ (truncateRecursiveOperator A s N x) = _
  rw [truncateRecursiveOperator, _root_.sum_apply, map_sum]
  simp only [coordinateEval_apply, recursiveOperatorTerm_apply_block A s,
    Finset.sum_ite_eq', Finset.mem_range]

theorem truncateRecursiveOperator_apply_scalar (N n : ℕ) (x : X) :
    truncateRecursiveOperator A s N x (scalarCoordinate n) = if n < N then s n x else 0 := by
  change coordinateEval _ (truncateRecursiveOperator A s N x) = _
  rw [truncateRecursiveOperator, _root_.sum_apply, map_sum]
  simp only [coordinateEval_apply, recursiveOperatorTerm_apply_scalar A s,
    Finset.sum_ite_eq', Finset.mem_range]

theorem truncateRecursiveOperator_apply_infinity (N : ℕ) (x : X) :
    truncateRecursiveOperator A s N x infinityCoordinate = 0 := by
  change coordinateEval _ (truncateRecursiveOperator A s N x) = _
  rw [truncateRecursiveOperator, _root_.sum_apply, map_sum]
  simp only [coordinateEval_apply, recursiveOperatorTerm_apply_infinity A s, Finset.sum_const_zero]

theorem truncateRecursiveOperator_compact (N : ℕ) (hA : ∀ n, IsCompactOperator (A n)) :
    IsCompactOperator (truncateRecursiveOperator A s N) := by
  change (∑ n ∈ Finset.range N, recursiveOperatorTerm A s n) ∈
    compactOperator (RingHom.id ℝ) X C₀(RecursiveCoordinates I, ℝ)
  apply Submodule.sum_mem
  intro n _
  change IsCompactOperator
    ((insertCoordinatesCLM (blockCoordinate n)).comp (A n) +
      (insertScalar (scalarCoordinate (I := I) n)).comp (s n))
  exact ((hA n).clm_comp (insertCoordinatesCLM (blockCoordinate n))).add
    ((isCompactOperator_of_locallyCompactSpace_dom (s n)).clm_comp
      (insertScalar (scalarCoordinate (I := I) n)))

/-- The finite block and scalar truncations converge in operator norm,
using the actual supremum norm of the discrete `c₀` target. -/
theorem tendsto_truncateRecursiveOperator
    (T : X →L[ℝ] C₀(RecursiveCoordinates I, ℝ))
    (hBlock : ∀ x n i, T x (blockCoordinate n i) = A n x i)
    (hScalar : ∀ x n, T x (scalarCoordinate n) = s n x)
    (hInfinity : ∀ x, T x infinityCoordinate = 0)
    (hBoundBlock : ∀ n x i, ‖A n x i‖ ≤ 2 / ((n : ℝ) + 1) * ‖x‖)
    (hBoundScalar : ∀ n x, ‖s n x‖ ≤ 2 / ((n : ℝ) + 1) * ‖x‖) :
    Tendsto (truncateRecursiveOperator A s) atTop (𝓝 T) := by
  refine (tendsto_iff_norm_sub_tendsto_zero
    (f := truncateRecursiveOperator A s) (a := atTop)).mpr ?_
  have hTail : Tendsto (fun N : ℕ ↦ (2 : ℝ) / ((N : ℝ) + 1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  refine squeeze_zero (fun N ↦ norm_nonneg (truncateRecursiveOperator A s N - T)) ?_ hTail
  intro N
  apply (truncateRecursiveOperator A s N - T).opNorm_le_bound (by positivity)
  intro x
  change ‖(truncateRecursiveOperator A s N x - T x).toBCF‖ ≤ _
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro j
  change ‖truncateRecursiveOperator A s N x j - T x j‖ ≤ _
  have hMono (n : ℕ) (hn : N ≤ n) :
      (2 : ℝ) / ((n : ℝ) + 1) * ‖x‖ ≤ 2 / ((N : ℝ) + 1) * ‖x‖ := by
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by
      simp only [← Nat.cast_succ]
      exact_mod_cast Nat.succ_le_succ hn)
  rcases j with ⟨n, i⟩ | (n | ⟨⟩)
  · change ‖truncateRecursiveOperator A s N x (blockCoordinate n i) - T x (blockCoordinate n i)‖ ≤ _
    rw [truncateRecursiveOperator_apply_block, hBlock]
    split_ifs with hn
    · rw [sub_self, norm_zero]
      positivity
    · rw [zero_sub, norm_neg]
      exact (hBoundBlock n x i).trans (hMono n (Nat.le_of_not_gt hn))
  · change ‖truncateRecursiveOperator A s N x (scalarCoordinate n) - T x (scalarCoordinate n)‖ ≤ _
    rw [truncateRecursiveOperator_apply_scalar, hScalar]
    split_ifs with hn
    · rw [sub_self, norm_zero]
      positivity
    · rw [zero_sub, norm_neg]
      exact (hBoundScalar n x).trans (hMono n (Nat.le_of_not_gt hn))
  · change ‖truncateRecursiveOperator A s N x infinityCoordinate - T x infinityCoordinate‖ ≤ _
    rw [truncateRecursiveOperator_apply_infinity, hInfinity, sub_self, norm_zero]
    positivity

/-- A recursive step is compact if its compact block terms and rank-one
scalar terms have the source's uniform `2/(n+1)` tail bound. -/
theorem compact_of_recursiveCoordinateFormulas
    (T : X →L[ℝ] C₀(RecursiveCoordinates I, ℝ))
    (hA : ∀ n, IsCompactOperator (A n))
    (hBlock : ∀ x n i, T x (blockCoordinate n i) = A n x i)
    (hScalar : ∀ x n, T x (scalarCoordinate n) = s n x)
    (hInfinity : ∀ x, T x infinityCoordinate = 0)
    (hBoundBlock : ∀ n x i, ‖A n x i‖ ≤ 2 / ((n : ℝ) + 1) * ‖x‖)
    (hBoundScalar : ∀ n x, ‖s n x‖ ≤ 2 / ((n : ℝ) + 1) * ‖x‖) :
    IsCompactOperator T := by
  apply isCompactOperator_of_tendsto
    (tendsto_truncateRecursiveOperator A s T hBlock hScalar hInfinity hBoundBlock hBoundScalar)
  exact Eventually.of_forall fun N ↦ truncateRecursiveOperator_compact A s N hA

end

end Papers.ComplexityPolishSubgroups20261115.SaintRaymondRealizations
