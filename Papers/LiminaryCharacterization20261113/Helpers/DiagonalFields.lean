module

public import Papers.LiminaryCharacterization20261113.Helpers.AlgebraConstructions
public import Mathlib.Analysis.SpecificLimits.Normed
public import Papers.LiminaryCharacterization20261113.Helpers.Spectra

/-! # Summable diagonal compact-operator fields -/

@[expose] public section

namespace Papers.LiminaryCharacterization20261113

open Set Filter Topology
open scoped ZeroAtInfty ENNReal

-- @node: standardBasisVector
/-- For [a coordinate index n](hyp:n), the [standard basis vector](goal) has value one at
coordinate n and zero elsewhere in the space of square-summable complex sequences. -/
noncomputable def standardBasisVector (n : ℕ) : StandardHilbert := lp.single 2 n (1 : ℂ)

-- @node: standardBasisVector_norm
/-- [Every standard basis vector has norm one](goal). -/
lemma standardBasisVector_norm (n : ℕ) : ‖standardBasisVector n‖ = 1 := by
  simp [standardBasisVector, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]

/-- For [a coordinate index n](hyp:n), the [standard coordinate projection](goal) is the
compact rank-one orthogonal projection onto the n-th standard basis vector. -/
-- @node: standardBasisProjection
noncomputable def standardBasisProjection (n : ℕ) : K :=
  ⟨InnerProductSpace.rankOne ℂ (standardBasisVector n) (standardBasisVector n), by
    rw [InnerProductSpace.rankOne_def']
    have h : IsCompactOperator (innerSL ℂ (standardBasisVector n)) :=
      isCompactOperator_of_locallyCompactSpace_dom _
    exact h.clm_comp (ContinuousLinearMap.toSpanSingleton ℂ (standardBasisVector n))⟩

-- @node: standardBasisProjection_norm
/-- [The orthogonal projection onto any standard coordinate has operator norm one](goal). -/
lemma standardBasisProjection_norm (n : ℕ) : ‖standardBasisProjection n‖ = 1 := by
  change ‖InnerProductSpace.rankOne ℂ (standardBasisVector n) (standardBasisVector n)‖ = 1
  simp [standardBasisVector_norm]

-- @node: standardBasisProjection_apply_basis
/-- [Projection onto coordinate n leaves the m-th standard basis vector unchanged when
n equals m and sends it to zero otherwise](goal). -/
lemma standardBasisProjection_apply_basis (n m : ℕ) :
    (standardBasisProjection n).1 (standardBasisVector m) =
      if n = m then standardBasisVector m else 0 := by
  classical
  change InnerProductSpace.rankOne ℂ _ _ _ = _
  rw [InnerProductSpace.rankOne_apply]
  simp only [standardBasisVector, lp.inner_single_left]
  split_ifs with h
  · subst m
    simp
  · simp [Pi.single_eq_of_ne h]

variable {X : Type*} [TopologicalSpace X]

/-- From [a continuous real function f vanishing at infinity on the topological space X](hyp:f,X)
and [a coordinate index n](hyp:n), the [single-entry diagonal field](goal) assigns to each
point the value of f times the orthogonal projection onto coordinate n. -/
-- @node: diagonalEntryField
noncomputable def diagonalEntryField (f : C₀(X, ℝ)) (n : ℕ) : CompactOperatorFields X where
  toFun x := ⟨(f x : ℂ) • (standardBasisProjection n).1,
    (standardBasisProjection n).2.smul (f x : ℂ)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (Complex.continuous_ofReal.comp f.continuous).smul continuous_const
  zero_at_infty' := by
    apply tendsto_subtype_rng.mpr
    change Tendsto (fun x ↦ (f x : ℂ) • (standardBasisProjection n).1)
      (cocompact X) (𝓝 (0 : StandardHilbert →L[ℂ] StandardHilbert))
    have hc : Tendsto (fun x : X ↦ (f x : ℂ)) (cocompact X) (𝓝 (0 : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 0).comp (zero_at_infty f)
    have h : Tendsto (fun x : X ↦ (f x : ℂ) • (standardBasisProjection n).1)
        (cocompact X) (𝓝 ((0 : ℂ) • (standardBasisProjection n).1)) :=
      hc.smul_const (standardBasisProjection n).1
    simpa only [zero_smul] using h

-- @node: diagonalEntryField_norm_le
/-- [The supremum operator norm of a single-entry diagonal field is at most the supremum
norm of its real coefficient function](goal). -/
lemma diagonalEntryField_norm_le (f : C₀(X, ℝ)) (n : ℕ) :
    ‖diagonalEntryField f n‖ ≤ ‖f‖ := by
  change ‖(diagonalEntryField f n).toBCF‖ ≤ ‖f‖
  apply (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr
  intro x
  change ‖(f x : ℂ) • (standardBasisProjection n).1‖ ≤ ‖f‖
  rw [norm_smul]
  change ‖(f x : ℂ)‖ * ‖standardBasisProjection n‖ ≤ ‖f‖
  rw [standardBasisProjection_norm, mul_one]
  rw [Complex.norm_real]
  exact f.toBCF.norm_coe_le_norm x

-- @node: diagonalEntryField_apply_basis
/-- [At any point x, the field with coefficient f in coordinate n sends the m-th basis
vector to f at x times that vector if n equals m, and to zero otherwise](goal). -/
lemma diagonalEntryField_apply_basis (f : C₀(X, ℝ)) (n m : ℕ) (x : X) :
    (diagonalEntryField f n x).1 (standardBasisVector m) =
      if n = m then (f x : ℂ) • standardBasisVector m else 0 := by
  change (f x : ℂ) • (standardBasisProjection n).1 (standardBasisVector m) = _
  rw [standardBasisProjection_apply_basis]
  split_ifs <;> simp

/-- If [the supremum norm of the n-th coefficient function is at most one half raised to
the power n + 1](hyp:hf), then [the corresponding single-entry diagonal fields form a
summable series in the supremum operator norm](goal). -/
-- @node: diagonalEntryField_summable
lemma diagonalEntryField_summable (f : ℕ → C₀(X, ℝ))
    (hf : ∀ n, ‖f n‖ ≤ (1 / 2 : ℝ) ^ (n + 1)) :
    Summable (fun n ↦ diagonalEntryField (f n) n) := by
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun n ↦ norm_nonneg _) (fun n ↦
    (diagonalEntryField_norm_le (f n) n).trans (hf n))
  simpa only [pow_succ] using
    (summable_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).mul_right
      (1 / 2 : ℝ)

/-- For [a sequence f of continuous real functions vanishing at infinity on the topological
space X](hyp:f,X), the [diagonal field](goal) is the infinite sum of the single-entry
fields with coefficient f indexed by n in coordinate n.

The sum is interpreted as zero if the series is not summable. -/
-- @node: diagonalField
noncomputable def diagonalField (f : ℕ → C₀(X, ℝ)) : CompactOperatorFields X :=
  ∑' n, diagonalEntryField (f n) n

/-- If [the n-th coefficient has supremum norm at most one half raised to the power
n + 1](hyp:hf), then [the finite diagonal truncations converge to the diagonal field in
the supremum operator norm as the number of retained coordinates tends to infinity](goal). -/
-- @node: diagonalField_tendsto_truncations
lemma diagonalField_tendsto_truncations (f : ℕ → C₀(X, ℝ))
    (hf : ∀ n, ‖f n‖ ≤ (1 / 2 : ℝ) ^ (n + 1)) :
    Tendsto (fun N ↦ ∑ n ∈ Finset.range N, diagonalEntryField (f n) n)
      atTop (𝓝 (diagonalField f)) :=
  (diagonalEntryField_summable f hf).hasSum.tendsto_sum_nat

/-- If [the n-th coefficient has supremum norm at most one half raised to the power
n + 1](hyp:hf), then [at every point x the diagonal field sends the m-th standard basis
vector to the value of the m-th coefficient at x times that vector](goal). -/
-- @node: diagonalField_apply_basis
lemma diagonalField_apply_basis (f : ℕ → C₀(X, ℝ))
    (hf : ∀ n, ‖f n‖ ≤ (1 / 2 : ℝ) ^ (n + 1)) (m : ℕ) (x : X) :
    (diagonalField f x).1 (standardBasisVector m) =
      (f m x : ℂ) • standardBasisVector m := by
  classical
  let ev : CompactOperatorFields X →+ StandardHilbert :=
    { toFun := fun a ↦ (a x).1 (standardBasisVector m)
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hev : Continuous ev := by
    exact (ContinuousLinearMap.apply ℂ StandardHilbert (standardBasisVector m)).continuous.comp
        (continuous_subtype_val.comp
          ((BoundedContinuousFunction.lipschitz_eval_const x).continuous.comp
            ZeroAtInftyContinuousMap.isometry_toBCF.continuous))
  have hs : HasSum (fun n ↦ ev (diagonalEntryField (f n) n)) (ev (diagonalField f)) :=
    (diagonalEntryField_summable f hf).hasSum.map ev hev
  have hterm (n : ℕ) : ev (diagonalEntryField (f n) n) =
      if n = m then (f m x : ℂ) • standardBasisVector m else 0 := by
    change (diagonalEntryField (f n) n x).1 (standardBasisVector m) = _
    rw [diagonalEntryField_apply_basis]
    split_ifs with h
    · subst n; rfl
    · rfl
  simp_rw [hterm] at hs
  exact hs.unique (hasSum_ite_eq m _)

/-- [The adjoint of a standard coordinate projection multiplied by that projection equals
the projection itself](goal). -/
-- @node: standardBasisProjection_star_mul_self
lemma standardBasisProjection_star_mul_self (n : ℕ) :
    star (standardBasisProjection n) * standardBasisProjection n =
      standardBasisProjection n := by
  apply Subtype.ext
  change star (InnerProductSpace.rankOne ℂ _ _) * InnerProductSpace.rankOne ℂ _ _ = _
  rw [ContinuousLinearMap.star_eq_adjoint, InnerProductSpace.adjoint_rankOne]
  exact InnerProductSpace.isIdempotentElem_rankOne_self (standardBasisVector_norm n)

/-- For [a continuous real function f vanishing at infinity on the topological space X](hyp:f,X),
the [coefficient square-root function](goal) takes the nonnegative square root of f at each
point, with value zero wherever f is negative; it is continuous and vanishes at infinity. -/
-- @node: nonnegativeCoefficientSqrt
noncomputable def nonnegativeCoefficientSqrt (f : C₀(X, ℝ)) : C₀(X, ℝ) where
  toFun x := Real.sqrt (f x)
  continuous_toFun := by fun_prop
  zero_at_infty' := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto (0 : ℝ)).comp (zero_at_infty f)

/-- If [f is nonnegative at every point](hyp:hf), then [its single-entry diagonal field in
coordinate n equals the adjoint of the field with coefficient the square root of f
multiplied by that same square-root field](goal). -/
-- @node: diagonalEntryField_eq_star_mul_self
lemma diagonalEntryField_eq_star_mul_self (f : C₀(X, ℝ))
    (hf : ∀ x, 0 ≤ f x) (n : ℕ) :
    diagonalEntryField f n =
      star (diagonalEntryField (nonnegativeCoefficientSqrt f) n) *
        diagonalEntryField (nonnegativeCoefficientSqrt f) n := by
  ext x : 1
  apply Subtype.ext
  change (f x : ℂ) • (standardBasisProjection n).1 =
    star ((Real.sqrt (f x) : ℂ) • (standardBasisProjection n).1) *
      ((Real.sqrt (f x) : ℂ) • (standardBasisProjection n).1)
  rw [star_smul, smul_mul_smul_comm]
  have hp := congrArg Subtype.val (standardBasisProjection_star_mul_self n)
  change star (standardBasisProjection n).1 * (standardBasisProjection n).1 =
    (standardBasisProjection n).1 at hp
  rw [hp]
  simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (hf x)]

-- @node: diagonalEntryField_positive
/-- If [f is nonnegative everywhere](hyp:hf), then [the single-entry diagonal field with
coefficient f in any coordinate n is positive](goal). -/
lemma diagonalEntryField_positive (f : C₀(X, ℝ)) (hf : ∀ x, 0 ≤ f x) (n : ℕ) :
    Positive (diagonalEntryField f n) := by
  let := CStarAlgebra.spectralOrder (CompactOperatorFields X)
  let := CStarAlgebra.spectralOrderedRing (CompactOperatorFields X)
  change 0 ≤ diagonalEntryField f n
  rw [diagonalEntryField_eq_star_mul_self f hf n]
  exact star_mul_self_nonneg _

/-- If [every coefficient is nonnegative at every point](hyp:hpos) and [the n-th coefficient
has supremum norm at most one half raised to the power n + 1](hyp:hf), then [the resulting
diagonal field is positive](goal). -/
-- @node: diagonalField_positive
lemma diagonalField_positive (f : ℕ → C₀(X, ℝ))
    (hpos : ∀ n x, 0 ≤ f n x)
    (hf : ∀ n, ‖f n‖ ≤ (1 / 2 : ℝ) ^ (n + 1)) :
    Positive (diagonalField f) := by
  let := CStarAlgebra.spectralOrder (CompactOperatorFields X)
  let := CStarAlgebra.spectralOrderedRing (CompactOperatorFields X)
  change 0 ≤ diagonalField f
  apply ge_of_tendsto (diagonalField_tendsto_truncations f hf)
  exact Filter.Eventually.of_forall fun N ↦ Finset.sum_nonneg fun n _ ↦
    diagonalEntryField_positive (f n) (hpos n) n

end Papers.LiminaryCharacterization20261113

