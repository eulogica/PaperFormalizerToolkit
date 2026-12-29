module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachCompactRealizationAssembly
public import Papers.ComplexityPolishSubgroups20261115.Helpers.OperatorRangeStages
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiAmbientSuccessor
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiExactAmbientPointclass

/-!
# Compact operators with ranges of exact multiplicative class

Let `T` be a compact injection of a separable Banach space `E` into the Hilbert space whose range
has the exact additive class `1 + a + 1`. The operator that sends a null sequence `x` in `E` to the
null sequence with terms `2 ^ (-n) T (x n)` is a compact injection. Its range is reached at the
Solecki stage `a + 1`, because this holds for `T` with a uniform control of the norm. In stage `a`
the range is not a countable union of sets of multiplicative class two, by a category argument.
Therefore the range has the exact multiplicative class `1 + a + 2`.

These ranges have the classes of Saint-Raymond's recursive compact operators (1976, Theorems 21 and
23 and Corollary 24). The construction and the proof here are different.
-/

@[expose] public section

noncomputable section

namespace Papers.ComplexityPolishSubgroups20261115.C0Sum

open Set Filter Topology TopologicalSpace BorelHierarchy BanachRealizations OperatorStage
open scoped ZeroAtInfty Ordinal

/-- An operator that is approximated in norm by compact operators is compact. -/
theorem isCompactOperator_of_norm_sub_le {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] {A : ℕ → V →L[ℝ] W} {S : V →L[ℝ] W}
    (hA : ∀ N, IsCompactOperator (A N)) {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0))
    (h : ∀ N, ‖A N - S‖ ≤ c N) : IsCompactOperator S := by
  have hlim : Tendsto A atTop (𝓝 S) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) h hc
  exact isCompactOperator_of_tendsto hlim (Eventually.of_forall hA)

section Operator

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : E →L[ℝ] Y)

theorem pow_inv_le_one (n : ℕ) : ((2 : ℝ) ^ n)⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)

theorem norm_term_le (x : C₀(ℕ, E)) (n : ℕ) :
    ‖((2 : ℝ) ^ n)⁻¹ • T (x n)‖ ≤ ((2 : ℝ) ^ n)⁻¹ * (‖T‖ * ‖x n‖) := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (T.le_opNorm _) (by positivity)

omit [NormedSpace ℝ E] in
theorem norm_coord_le (x : C₀(ℕ, E)) (n : ℕ) : ‖x n‖ ≤ ‖x‖ := x.toBCF.norm_coe_le_norm n

omit [NormedSpace ℝ E] in
theorem norm_le_of_coord {x : C₀(ℕ, E)} {C : ℝ} (hC : 0 ≤ C) (h : ∀ n, ‖x n‖ ≤ C) : ‖x‖ ≤ C :=
  (BoundedContinuousFunction.norm_le (f := x.toBCF) hC).mpr h

/-- The weighted sum of copies of an operator, as a linear map. -/
def sumLinear : C₀(ℕ, E) →ₗ[ℝ] C₀(ℕ, Y) where
  toFun x :=
    { toFun := fun n ↦ ((2 : ℝ) ^ n)⁻¹ • T (x n)
      continuous_toFun := continuous_of_discreteTopology
      zero_at_infty' := by
        rw [Filter.cocompact_eq_cofinite, Nat.cofinite_eq_atTop]
        have h1 : Tendsto (fun n ↦ ‖T‖ * ‖x n‖) atTop (𝓝 0) := by
          simpa only [norm_zero, mul_zero] using (tendsto_coord x).norm.const_mul ‖T‖
        refine squeeze_zero_norm (fun n ↦ (norm_term_le T x n).trans ?_) h1
        exact mul_le_of_le_one_left (by positivity) (pow_inv_le_one n) }
  map_add' x y := by
    ext n
    change ((2 : ℝ) ^ n)⁻¹ • T (x n + y n) = ((2 : ℝ) ^ n)⁻¹ • T (x n) + ((2 : ℝ) ^ n)⁻¹ • T (y n)
    rw [map_add, smul_add]
  map_smul' c x := by
    ext n
    change ((2 : ℝ) ^ n)⁻¹ • T (c • x n) = c • ((2 : ℝ) ^ n)⁻¹ • T (x n)
    rw [map_smul, smul_comm]

/-- The weighted sum of copies of an operator. -/
def sumOperator : C₀(ℕ, E) →L[ℝ] C₀(ℕ, Y) :=
  (sumLinear T).mkContinuous ‖T‖ fun x ↦ by
    refine norm_le_of_coord (by positivity) fun n ↦ (norm_term_le T x n).trans ?_
    refine (mul_le_of_le_one_left (by positivity) (pow_inv_le_one n)).trans ?_
    exact mul_le_mul_of_nonneg_left (norm_coord_le x n) (norm_nonneg _)

theorem sumOperator_apply (x : C₀(ℕ, E)) (n : ℕ) :
    sumOperator T x n = ((2 : ℝ) ^ n)⁻¹ • T (x n) := rfl

theorem sumOperator_injective (hT : Function.Injective T) :
    Function.Injective (sumOperator T) := by
  intro x y h
  ext n
  have h1 := congrArg (fun z : C₀(ℕ, Y) ↦ z n) h
  simp only [sumOperator_apply] at h1
  exact hT (smul_right_injective Y (inv_ne_zero (pow_ne_zero n two_ne_zero)) h1)

/-- The evaluation at a coordinate. -/
def evalCLM (n : ℕ) : C₀(ℕ, E) →L[ℝ] E :=
  (c0TargetEval n).mkContinuous 1 fun x ↦ by
    rw [one_mul]
    exact norm_coord_le x n

@[simp] theorem evalCLM_apply (n : ℕ) (x : C₀(ℕ, E)) : evalCLM n x = x n := rfl

theorem sumOperator_single (n : ℕ) (e : E) :
    sumOperator T (c0TargetSingle n e) = c0TargetSingle n (((2 : ℝ) ^ n)⁻¹ • T e) := by
  ext j
  rw [sumOperator_apply, c0TargetSingle_apply, c0TargetSingle_apply]
  by_cases h : j = n
  · rw [if_pos h, if_pos h, h]
  · rw [if_neg h, if_neg h, map_zero, smul_zero]

theorem sumOperator_compact [CompleteSpace Y] (hT : IsCompactOperator T) :
    IsCompactOperator (sumOperator T) := by
  let A (N : ℕ) : C₀(ℕ, E) →L[ℝ] C₀(ℕ, Y) := ∑ j ∈ Finset.range N,
    (c0TargetSingle j).comp ((((2 : ℝ) ^ j)⁻¹ • T).comp (evalCLM j))
  have hA (N : ℕ) : IsCompactOperator (A N) := by
    change A N ∈ compactOperator (RingHom.id ℝ) C₀(ℕ, E) C₀(ℕ, Y)
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    exact ((hT.smul (((2 : ℝ) ^ j)⁻¹)).comp_clm (evalCLM j)).clm_comp (c0TargetSingle j)
  have hAx (N : ℕ) (x : C₀(ℕ, E)) : A N x = c0TargetTruncation N (sumOperator T x) := by
    change (∑ j ∈ Finset.range N,
      (c0TargetSingle j).comp ((((2 : ℝ) ^ j)⁻¹ • T).comp (evalCLM j))) x = _
    rw [sum_apply]
    rfl
  have hdiff (N : ℕ) : ‖A N - sumOperator T‖ ≤ ((2 : ℝ) ^ N)⁻¹ * ‖T‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    refine norm_le_of_coord (by positivity) fun j ↦ ?_
    change ‖A N x j - sumOperator T x j‖ ≤ _
    rw [hAx, c0TargetTruncation_apply]
    by_cases hj : j < N
    · rw [if_pos hj, sub_self, norm_zero]
      positivity
    · rw [if_neg hj, zero_sub, norm_neg, mul_assoc]
      refine (norm_term_le T x j).trans (mul_le_mul ?_ ?_ (by positivity) (by positivity))
      · exact inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two (not_lt.mp hj))
      · exact mul_le_mul_of_nonneg_left (norm_coord_le x j) (norm_nonneg _)
  refine isCompactOperator_of_norm_sub_le hA ?_ hdiff
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num)
    (by norm_num)).mul_const ‖T‖
  simpa only [inv_pow, zero_mul] using h

end Operator

section Stages

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [SeparableSpace E] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [SeparableSpace Y]

local instance instSeparableNull (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [SeparableSpace Z] : SeparableSpace C₀(ℕ, Z) := separableSpace_c0Target

local instance instPolishNull (Z : Type*) [NormedAddCommGroup Z] [CompleteSpace Z]
    [SeparableSpace Z] : PolishSpace (Multiplicative Z) := inferInstanceAs (PolishSpace Z)

variable (T : E →L[ℝ] Y) (hT : Function.Injective T) (a : CountableOrdinal)

/-- The map of stages that is induced by a coordinate. -/
def stageEval (n : ℕ) :
    Space (sumOperator T) (sumOperator_injective T hT) a →ₗ[ℝ] Space T hT a :=
  OperatorStage.map _ _ a T hT ((2 : ℝ) ^ n • evalCLM n) fun x ↦ ⟨x n, by
    change T (x n) = (2 : ℝ) ^ n • ((2 : ℝ) ^ n)⁻¹ • T (x n)
    rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero n two_ne_zero), one_smul]⟩

/-- The map of stages that is induced by the inclusion of a coordinate. -/
def stageSingle (n : ℕ) :
    Space T hT a →ₗ[ℝ] Space (sumOperator T) (sumOperator_injective T hT) a :=
  OperatorStage.map _ _ a _ _ (((2 : ℝ) ^ n)⁻¹ • c0TargetSingle n) fun e ↦
    ⟨c0TargetSingle n e, by
      rw [sumOperator_single, map_smul]
      rfl⟩

theorem stageEval_incl (n : ℕ) (x : C₀(ℕ, E)) :
    stageEval T hT a n (incl (sumOperator T) (sumOperator_injective T hT) a x) =
      incl T hT a (x n) := by
  apply val_injective T hT a
  change (2 : ℝ) ^ n • ((2 : ℝ) ^ n)⁻¹ • T (x n) = T (x n)
  rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero n two_ne_zero), one_smul]

theorem stageSingle_incl (n : ℕ) (e : E) :
    stageSingle T hT a n (incl T hT a e) =
      incl (sumOperator T) (sumOperator_injective T hT) a (c0TargetSingle n e) := by
  apply val_injective (sumOperator T) (sumOperator_injective T hT) a
  change ((2 : ℝ) ^ n)⁻¹ • c0TargetSingle n (T e) = sumOperator T (c0TargetSingle n e)
  rw [sumOperator_single, map_smul]

theorem stageEval_separates
    (y z : Space (sumOperator T) (sumOperator_injective T hT) a)
    (h : ∀ n, stageEval T hT a n y = stageEval T hT a n z) : y = z := by
  apply val_injective
  ext n
  have h1 := congrArg (val T hT a) (h n)
  exact smul_right_injective Y (pow_ne_zero n (two_ne_zero (α := ℝ))) h1

omit hT in
/-- The weighted sum of copies of an operator with a range of exact additive class has a range of
exact multiplicative class. -/
theorem sumOperator_range_class (hS : IsSigma Y (1 + a.val + 1) (range T))
    (hP : ¬ IsPi Y (1 + a.val + 1) (range T)) (hT : Function.Injective T) :
    IsPi C₀(ℕ, Y) (1 + a.val + 2) (range (sumOperator T)) ∧
      ¬ IsSigma C₀(ℕ, Y) (1 + a.val + 2) (range (sumOperator T)) := by
  let H := rangeSubgroup T hT
  let hR := sumOperator_injective T hT
  let R := rangeSubgroup (sumOperator T) hR
  have hrel : IsSigma (Space T hT a) 2 (range (incl T hT a)) := by
    have h1 := (soleckiRank_and_relative_sigmaTwo_of_exact_additive H a hS hP).2
    have h2 : (range (incl T hT a) : Set (Space T hT a)) =
        {x | Multiplicative.ofAdd (val T hT a x) ∈ H.subgroup} := by
      ext x
      exact mem_range_incl T hT a
    rw [h2]
    exact h1
  have hne : range (incl T hT a) ≠ univ := by
    intro huniv
    apply hP
    have hset : ((soleckiStage H a).subgroup : Set (Multiplicative Y)) = H.subgroup := by
      refine subset_antisymm (fun x hx ↦ ?_) (soleckiStage_contains H a)
      have h1 : (⟨x.toAdd, hx⟩ : Space T hT a) ∈ range (incl T hT a) := huniv ▸ mem_univ _
      exact (mem_range_incl T hT a).mp h1
    have h1 := (theorem_characterize_solecki H a).2.1.2
    rw [hset] at h1
    exact h1
  have hstage : (soleckiStage H a.succ).subgroup ≤ H.subgroup := by
    let : PseudoMetricSpace (Multiplicative Y) :=
      TopologicalSpace.pseudoMetrizableSpacePseudoMetric _
    have hpos : 0 < 1 + a.val + 1 := (zero_le).trans_lt (lt_add_one _)
    have h1 : IsPi (Multiplicative Y) (1 + a.val + 1 + 1) (H.subgroup : Set (Multiplicative Y)) :=
      IsSigma.to_pi_succ hpos hS
    refine soleckiStage_le_of_isPi H a.succ H.subgroup le_rfl ?_
    rw [CountableOrdinal.succ_val, ← add_assoc]
    exact h1
  obtain ⟨δ, hδ, hbound⟩ := exists_norm_le_of_stage_succ T hT a hstage
  have hsucc : (soleckiStage R a.succ).subgroup ≤ R.subgroup :=
    stage_succ_le_range (sumOperator T) hR a fun y hy ↦
      mem_range_of_approx (incl T hT a) (continuous_incl T hT a) (incl_injective T hT a)
        (continuous_smul_left T hT a) hrel hδ hbound (incl (sumOperator T) hR a)
        (stageEval T hT a) (fun n ↦ continuous_map _ _ a T hT _ _) (stageEval_incl T hT a)
        (stageEval_separates T hT a) hy
  have hset : ((soleckiStage R a.succ).subgroup : Set (Multiplicative C₀(ℕ, Y))) = R.subgroup :=
    subset_antisymm hsucc (soleckiStage_contains R a.succ)
  have hslice : (range (incl (sumOperator T) hR a) : Set (Space (sumOperator T) hR a)) =
      (soleckiSourceSlice R a : Set (soleckiStage R a).subgroup) := by
    ext x
    exact mem_range_incl (sumOperator T) hR a
  refine isPi_and_not_isSigma_ambient_of_relative_exactPiThree R a ?_ ?_
  · have h1 := (soleckiStage_succ_relative_ranks R a).1
    rw [hset] at h1
    exact h1
  · intro S h1
    refine not_isSigma_three (incl T hT a) (continuous_incl T hT a) (denseRange_incl T hT a)
      (continuous_smul_left T hT a) (continuous_smul_right T hT a) hrel hne
      (incl (sumOperator T) hR a) (continuous_incl _ hR a) (stageEval T hT a)
      (fun n ↦ continuous_map _ _ a T hT _ _) (stageSingle T hT a)
      (fun n ↦ continuous_map T hT a _ _ _ _) (stageEval_incl T hT a) (stageSingle_incl T hT a) ?_
    rw [hslice]
    exact h1

end Stages

end Papers.ComplexityPolishSubgroups20261115.C0Sum

#print axioms Papers.ComplexityPolishSubgroups20261115.C0Sum.sumOperator_range_class
