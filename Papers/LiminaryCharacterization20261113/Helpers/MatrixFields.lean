module

public import Papers.LiminaryCharacterization20261113.Helpers.ContinuousFields

/-! # Matrix coefficients for the hereditary diagonal realization

The compact-operator matrix units and their scalar fields give the generators used in
the compactly supported span in the AF part of the Fell-one construction.
-/

@[expose] public section

namespace Papers.LiminaryCharacterization20261113

open Set Filter Topology
open scoped ZeroAtInfty

/-- For [a row index i](hyp:i) and [a column index j](hyp:j), the [standard compact
matrix unit](goal) sends the j-th standard coordinate vector to the i-th and sends every
other standard coordinate vector to zero. -/
-- @node: standardMatrixUnit
noncomputable def standardMatrixUnit (i j : ℕ) : K :=
  ⟨InnerProductSpace.rankOne ℂ (standardBasisVector i) (standardBasisVector j), by
    rw [InnerProductSpace.rankOne_def']
    exact (isCompactOperator_of_locallyCompactSpace_dom
      (innerSL ℂ (standardBasisVector j))).clm_comp
        (ContinuousLinearMap.toSpanSingleton ℂ (standardBasisVector i))⟩

-- @node: standardMatrixUnit_norm
/-- [Every standard compact matrix unit has operator norm one](goal). -/
lemma standardMatrixUnit_norm (i j : ℕ) : ‖standardMatrixUnit i j‖ = 1 := by
  change ‖InnerProductSpace.rankOne ℂ (standardBasisVector i) (standardBasisVector j)‖ = 1
  simp [standardBasisVector_norm]

-- @node: standardMatrixUnit_apply_basis
/-- [The matrix unit in position (i, j) sends the n-th standard coordinate vector to
the i-th standard coordinate vector when j equals n, and to zero otherwise](goal). -/
lemma standardMatrixUnit_apply_basis (i j n : ℕ) :
    (standardMatrixUnit i j).1 (standardBasisVector n) =
      if j = n then standardBasisVector i else 0 := by
  classical
  change InnerProductSpace.rankOne ℂ _ _ _ = _
  rw [InnerProductSpace.rankOne_apply]
  simp only [standardBasisVector, lp.inner_single_left]
  split_ifs with h
  · subst n; simp
  · simp [Pi.single_eq_of_ne h]

-- @node: standardMatrixUnit_mul
/-- [The product of the matrix units in positions (i, j) and (k, l) is the matrix unit
in position (i, l) when j equals k, and is zero otherwise](goal). -/
lemma standardMatrixUnit_mul (i j k l : ℕ) :
    standardMatrixUnit i j * standardMatrixUnit k l =
      if j = k then standardMatrixUnit i l else 0 := by
  classical
  apply Subtype.ext
  apply standardBasisVector_ext
  intro n
  change (standardMatrixUnit i j).1
    ((standardMatrixUnit k l).1 (standardBasisVector n)) = _
  by_cases h : j = k <;> by_cases hn : l = n <;>
    simp [standardMatrixUnit_apply_basis, h, hn]

variable {X : Type} [TopologicalSpace X]

/-- For [a topological space X](hyp:X), [a continuous complex function g vanishing at
infinity](hyp:g), [a row index i](hyp:i), and [a column index j](hyp:j), the [associated
matrix-entry field](goal) assigns to each point the matrix unit in position (i, j)
multiplied by the value of g there. -/
-- @node: matrixEntryField
noncomputable def matrixEntryField (g : C₀(X, ℂ)) (i j : ℕ) : CompactOperatorFields X where
  toFun x := ⟨g x • (standardMatrixUnit i j).1,
    (standardMatrixUnit i j).2.smul (g x)⟩
  continuous_toFun := by fun_prop
  zero_at_infty' := by
    apply tendsto_subtype_rng.mpr
    change Tendsto (fun x ↦ g x • (standardMatrixUnit i j).1)
      (cocompact X) (𝓝 (0 : StandardHilbert →L[ℂ] StandardHilbert))
    simpa only [zero_smul] using
      (zero_at_infty g).smul_const (standardMatrixUnit i j).1

-- @node: matrixEntryField_apply_basis
/-- [At x, the matrix field with coefficient g in position (i, j) sends the n-th standard
coordinate vector to g(x) times the i-th standard coordinate vector when j equals n,
and to zero otherwise](goal). -/
lemma matrixEntryField_apply_basis (g : C₀(X, ℂ)) (i j n : ℕ) (x : X) :
    (matrixEntryField g i j x).1 (standardBasisVector n) =
      if j = n then g x • standardBasisVector i else 0 := by
  change g x • (standardMatrixUnit i j).1 (standardBasisVector n) = _
  rw [standardMatrixUnit_apply_basis]
  split_ifs <;> simp

-- @node: matrixEntryField_norm_le
/-- [The supremum operator norm of the matrix field with coefficient g in position
(i, j) is at most the supremum norm of g](goal). -/
lemma matrixEntryField_norm_le (g : C₀(X, ℂ)) (i j : ℕ) :
    ‖matrixEntryField g i j‖ ≤ ‖g‖ := by
  change ‖(matrixEntryField g i j).toBCF‖ ≤ ‖g‖
  apply (BoundedContinuousFunction.norm_le (norm_nonneg g)).mpr
  intro x
  change ‖g x • (standardMatrixUnit i j).1‖ ≤ ‖g‖
  rw [norm_smul]
  change ‖g x‖ * ‖standardMatrixUnit i j‖ ≤ ‖g‖
  rw [standardMatrixUnit_norm, mul_one]
  exact g.toBCF.norm_coe_le_norm x

/-- For continuous complex coefficients g and [h vanishing at infinity](hyp:h),
[the supremum operator norm of the difference between their matrix fields in the same
position (i, j) is at most the supremum norm of g minus h](goal). -/
-- @node: matrixEntryField_norm_sub_le
lemma matrixEntryField_norm_sub_le (g h : C₀(X, ℂ)) (i j : ℕ) :
    ‖matrixEntryField g i j - matrixEntryField h i j‖ ≤ ‖g - h‖ := by
  have heq : matrixEntryField g i j - matrixEntryField h i j =
      matrixEntryField (g - h) i j := by
    ext x : 1
    apply Subtype.ext
    change g x • (standardMatrixUnit i j).1 - h x • (standardMatrixUnit i j).1 =
      (g x - h x) • (standardMatrixUnit i j).1
    exact (sub_smul _ _ _).symm
  rw [heq]
  exact matrixEntryField_norm_le (g - h) i j

/-- If [a is a diagonal operator field with nonnegative coefficients, positive exactly
in the coordinates below w and bounded in norm by successive powers of one half](hyp:ha),
then [at x, multiplying the matrix field with coefficient g in position (i, j) by a on
both sides sends the n-th standard coordinate vector to g(x) times the chosen i-th and
j-th diagonal coefficients times the i-th coordinate vector when j equals n, and to zero
otherwise](goal). -/
-- @node: diagonalField_sandwich_matrixEntry_apply_basis
lemma diagonalField_sandwich_matrixEntry_apply_basis (w : X → ℕ)
    {a : CompactOperatorFields X} (ha : IsDiagonalField X w a)
    (g : C₀(X, ℂ)) (i j n : ℕ) (x : X) :
    ((a * matrixEntryField g i j * a) x).1 (standardBasisVector n) =
      if j = n then
        (g x * (Classical.choose ha i x : ℂ) * (Classical.choose ha j x : ℂ)) •
          standardBasisVector i
      else 0 := by
  classical
  have hdiag := (Classical.choose_spec ha).2.2
  change (a x).1 ((matrixEntryField g i j x).1
    ((a x).1 (standardBasisVector n))) = _
  rw [hdiag, map_smul, matrixEntryField_apply_basis]
  by_cases h : j = n
  · subst n
    simp only [ite_true, map_smul, hdiag, smul_smul]
    congr 1
    ring
  · simp [h]

/-- Suppose [a is a diagonal operator field with nonnegative coefficients, positive exactly
in the coordinates below w and bounded in norm by successive powers of one half](hyp:ha).
If [at each point g equals c times the chosen i-th and j-th diagonal coefficients](hyp:hgc),
then [the matrix field with coefficient g in position (i, j) belongs to the hereditary
algebra generated by a](goal). -/
-- @node: matrixEntryField_mem_hereditary_of_factorization
lemma matrixEntryField_mem_hereditary_of_factorization (w : X → ℕ)
    {a : CompactOperatorFields X} (ha : IsDiagonalField X w a)
    (g c : C₀(X, ℂ)) (i j : ℕ)
    (hgc : ∀ x, g x = c x * (Classical.choose ha i x : ℂ) *
      (Classical.choose ha j x : ℂ)) :
    matrixEntryField g i j ∈ hereditaryAlgebra a := by
  have heq : a * matrixEntryField c i j * a = matrixEntryField g i j := by
    ext x : 1
    apply Subtype.ext
    apply standardBasisVector_ext
    intro n
    rw [diagonalField_sandwich_matrixEntry_apply_basis w ha,
      matrixEntryField_apply_basis, hgc]
  rw [← heq]
  exact sandwich_mem_hereditaryAlgebra a (matrixEntryField c i j)

/-- Suppose [a is a diagonal operator field with nonnegative coefficients, positive exactly
in the coordinates below w and bounded in norm by successive powers of one half](hyp:ha).
If [g has compact support](hyp:hg) and [the closure of its nonzero set lies where w is at
least max(i, j) + 1](hyp:hsupport), then [the matrix field with coefficient g in position
(i, j) belongs to the hereditary algebra generated by a](goal). -/
-- @node: matrixEntryField_mem_hereditary_of_compactSupport
lemma matrixEntryField_mem_hereditary_of_compactSupport (w : X → ℕ)
    {a : CompactOperatorFields X} (ha : IsDiagonalField X w a)
    (g : C₀(X, ℂ)) (hg : HasCompactSupport g) (i j : ℕ)
    (hsupport : tsupport g ⊆ {x | max i j + 1 ≤ w x}) :
    matrixEntryField g i j ∈ hereditaryAlgebra a := by
  classical
  let f := Classical.choose ha
  have hf := (Classical.choose_spec ha).1
  let q : X → ℂ := fun x ↦ g x / ((f i x : ℂ) * (f j x : ℂ))
  have hsub : tsupport q ⊆ tsupport g := by
    apply closure_mono
    intro x hx
    contrapose! hx
    simp only [Function.mem_support, not_not] at hx ⊢
    simp [q, hx]
  have hne (x : X) (hx : x ∈ tsupport g) :
      (f i x : ℂ) ≠ 0 ∧ (f j x : ℂ) ≠ 0 := by
    have hmax := hsupport hx
    have hi : 0 < f i x := (hf i x).2.mpr (by
      have := le_max_left i j; dsimp at hmax; omega)
    have hj : 0 < f j x := (hf j x).2.mpr (by
      have := le_max_right i j; dsimp at hmax; omega)
    exact ⟨by exact_mod_cast ne_of_gt hi, by exact_mod_cast ne_of_gt hj⟩
  have hcont : Continuous q := by
    apply continuous_of_tsupport
    intro x hx
    have hxg := hsub hx
    have hden : Continuous (fun y ↦ (f i y : ℂ) * (f j y : ℂ)) := by fun_prop
    exact g.continuous.continuousAt.div hden.continuousAt
      (mul_ne_zero (hne x hxg).1 (hne x hxg).2)
  have hcq : HasCompactSupport q :=
    hg.of_isClosed_subset (isClosed_tsupport q) hsub
  let c : C₀(X, ℂ) := ⟨⟨q, hcont⟩, hcq.is_zero_at_infty⟩
  apply matrixEntryField_mem_hereditary_of_factorization w ha g c i j
  intro x
  by_cases hx : x ∈ tsupport g
  · change g x = (g x / ((f i x : ℂ) * (f j x : ℂ))) *
      (f i x : ℂ) * (f j x : ℂ)
    rw [mul_assoc, div_mul_cancel₀ _ (mul_ne_zero (hne x hx).1 (hne x hx).2)]
  · have hxzero := image_eq_zero_of_notMem_tsupport hx
    change g x = q x * (f i x : ℂ) * (f j x : ℂ)
    simp [q, hxzero]

end Papers.LiminaryCharacterization20261113
