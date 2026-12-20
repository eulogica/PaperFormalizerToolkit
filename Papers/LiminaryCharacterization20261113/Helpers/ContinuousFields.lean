module

public import Papers.LiminaryCharacterization20261113.Helpers.Realization
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Topology.Semicontinuity.Defs
public import Mathlib.Topology.Clopen
public import Papers.LiminaryCharacterization20261113.Helpers.PositiveC0
public import Papers.LiminaryCharacterization20261113.Helpers.DiagonalFields

/-! # Hereditary diagonal fields realizing prescribed dimension weights -/

@[expose] public section

namespace Papers.LiminaryCharacterization20261113

open Set TopologicalSpace
open scoped Topology ZeroAtInfty

-- @env: S4
variable (X : Type) [TopologicalSpace X]

-- @node: ass:fell-one-space
/-- The [Fell-one space condition](goal) on [the topological space X](hyp:X) requires
[at least one point](step:1), [a compact neighborhood at every point](step:2),
[a countable basis of open sets](step:3), and
[disjoint open neighborhoods for any two distinct points](step:4). -/
def FellOneSpace : Prop :=
  Nonempty X ∧ _root_.LocallyCompactSpace X ∧ SecondCountableTopology X ∧ T2Space X

-- @node: ass:fell-one-function
/-- The [Fell-one weight condition](goal) for [a natural-number-valued function w](hyp:w)
on [the topological space X](hyp:X) requires [w to be at least one everywhere](step:1)
and [w to be lower semicontinuous, so each strict superlevel set is open](step:2). -/
def FellOneFunction (w : X → ℕ) : Prop := (∀ x, 1 ≤ w x) ∧ LowerSemicontinuous w

-- @node: ass:fell-one-zero-dimensional
/-- The [Fell-one zero-dimensionality condition](goal) on [the topological space X](hyp:X)
means that its sets which are both open and closed form a basis for its topology. -/
def FellOneZeroDimensional : Prop := IsTopologicalBasis {U : Set X | IsClopen U}

/-- Given [a positive finite number of cells](hyp:s) and [a family of that many subsets](hyp:V)
of [the topological space X](hyp:X), the [finite cell union](goal) is their union.

A positive count permits padding an empty refinement with an empty cell. -/
def finiteCellUnion (s : {s : ℕ // 0 < s}) -- @realizes s(positive finite cell count)
    (V : Fin s.1 → Set X) : Set X := ⋃ i, V i

/-- For [a natural-number-valued weight w](hyp:w) and [a compact-operator field a](hyp:a)
on [the topological space X](hyp:X), the [prescribed diagonal-field condition](goal)
means that there are continuous real coefficient functions vanishing at infinity such that
[the coefficient indexed by n is nonnegative and is positive exactly where w is at least
n + 1](step:1), [its supremum norm is at most one half raised to the power n + 1](step:2),
and [a sends the n-th standard coordinate vector to that coefficient times the vector
at every point](step:3). -/
def IsDiagonalField (w : X → ℕ) (a : CompactOperatorFields X) : Prop :=
  ∃ f : ℕ → C₀(X, ℝ),
    (∀ n x, 0 ≤ f n x ∧ (0 < f n x ↔ n + 1 ≤ w x)) ∧
    (∀ n, ‖f n‖ ≤ (1 / 2 : ℝ) ^ (n + 1)) ∧
    (∀ n x, (a x).1 (standardBasisVector n) =
      (f n x : ℂ) • standardBasisVector n)
    -- @realizes k(positive matrix index, encoded as n+1)

-- @node: fellOne_diagonal_coefficients_exists
/-- If [X is nonempty, locally compact, second countable, and Hausdorff](hyp:hX) and
[w is a lower semicontinuous natural-number-valued function that is at least one
everywhere](hyp:hw), then [there are continuous real functions vanishing at infinity,
indexed by nonnegative integers n, whose values are nonnegative and positive exactly where
w is at least n + 1, and whose supremum norms are at most one half raised to the power
n + 1](goal). -/
lemma fellOne_diagonal_coefficients_exists (w : X → ℕ)
    (hX : FellOneSpace X) (hw : FellOneFunction X w) :
    ∃ f : ℕ → C₀(X, ℝ),
      (∀ n x, 0 ≤ f n x ∧ (0 < f n x ↔ n + 1 ≤ w x)) ∧
      (∀ n, ‖f n‖ ≤ (1 / 2 : ℝ) ^ (n + 1)) := by
  have : LocallyCompactSpace X := hX.2.1
  have : SecondCountableTopology X := hX.2.2.1
  have : T2Space X := hX.2.2.2
  have hopen (n : ℕ) : IsOpen {x : X | n + 1 ≤ w x} := by
    simpa only [Nat.succ_le_iff] using hw.2.isOpen n
  have hex (n : ℕ) := exists_nonnegative_c0_pos_iff_mem_open
    {x : X | n + 1 ≤ w x} (hopen n) ((1 / 2 : ℝ) ^ (n + 1)) (by positivity)
  choose f hf hnorm using hex
  exact ⟨f, hf, hnorm⟩

-- @node: fellOne_diagonal_field_exists
/-- If [X is nonempty, locally compact, second countable, and Hausdorff](hyp:hX) and
[w is a lower semicontinuous natural-number-valued function that is at least one
everywhere](hyp:hw), then [there exists a compact-operator field satisfying the prescribed
diagonal-field condition for w](goal). -/
lemma fellOne_diagonal_field_exists (w : X → ℕ)
    (hX : FellOneSpace X) (hw : FellOneFunction X w) :
    ∃ a : CompactOperatorFields X, IsDiagonalField X w a := by
  obtain ⟨f, hf, hnorm⟩ := fellOne_diagonal_coefficients_exists X w hX hw
  exact ⟨diagonalField f, f, hf, hnorm, diagonalField_apply_basis f hnorm⟩

-- @node: fellOne_positive_diagonal_field_exists
/-- If [X is nonempty, locally compact, second countable, and Hausdorff](hyp:hX) and
[w is a lower semicontinuous natural-number-valued function that is at least one
everywhere](hyp:hw), then [there exists a positive compact-operator field satisfying the
prescribed diagonal-field condition for w](goal). -/
lemma fellOne_positive_diagonal_field_exists (w : X → ℕ)
    (hX : FellOneSpace X) (hw : FellOneFunction X w) :
    ∃ a : CompactOperatorFields X, Positive a ∧ IsDiagonalField X w a := by
  obtain ⟨f, hf, hnorm⟩ := fellOne_diagonal_coefficients_exists X w hX hw
  refine ⟨diagonalField f, diagonalField_positive f (fun n x ↦ (hf n x).1) hnorm, ?_⟩
  exact ⟨f, hf, hnorm, diagonalField_apply_basis f hnorm⟩

-- @node: diagonalField_first_basis_ne_zero
/-- If [w is lower semicontinuous and at least one everywhere](hyp:hw) and
[a satisfies the prescribed diagonal-field condition for w](hyp:ha), then
[at every point x, a sends the first standard coordinate vector to a nonzero vector](goal). -/
lemma diagonalField_first_basis_ne_zero (w : X → ℕ) (hw : FellOneFunction X w)
    {a : CompactOperatorFields X} (ha : IsDiagonalField X w a) (x : X) :
    (a x).1 (standardBasisVector 0) ≠ 0 := by
  obtain ⟨f, hf, _, hdiag⟩ := ha
  rw [hdiag]
  have hpos : 0 < f 0 x := (hf 0 x).2.mpr (hw.1 x)
  apply smul_ne_zero
  · exact_mod_cast ne_of_gt hpos
  · intro heq
    have hnorm := standardBasisVector_norm 0
    rw [heq, norm_zero] at hnorm
    norm_num at hnorm

variable {X}

-- @node: standardBasisVector_orthonormal
/-- [The standard coordinate vectors form an orthonormal family over the complex numbers:
each has norm one, and distinct vectors are orthogonal](goal). -/
lemma standardBasisVector_orthonormal : Orthonormal ℂ standardBasisVector := by
  rw [orthonormal_iff_ite]
  intro i j
  simp [standardBasisVector, lp.inner_single_left, Pi.single_apply]

-- @node: standardBasisVector_ext
/-- If [two bounded complex-linear operators on the standard Hilbert space agree on every
standard coordinate vector](hyp:h), then [the operators are equal](goal). -/
lemma standardBasisVector_ext {T S : StandardHilbert →L[ℂ] StandardHilbert}
    (h : ∀ n, T (standardBasisVector n) = S (standardBasisVector n)) : T = S := by
  apply lp.ext_continuousLinearMap (by norm_num : (2 : ENNReal) ≠ ⊤)
  intro i
  apply ContinuousLinearMap.ext
  intro z
  have hz : lp.single 2 i z = z • standardBasisVector i := by
    simp [standardBasisVector, ← lp.single_smul]
  change T (lp.single 2 i z) = S (lp.single 2 i z)
  rw [hz, map_smul, map_smul, h]

-- @node: diagonalField_eq_finite_sum_at
/-- If [a satisfies the prescribed diagonal-field condition for w](hyp:ha), then
[at each point x, a equals the sum of the projections onto the first w(x) standard
coordinates, weighted by the corresponding coefficients chosen from that condition](goal). -/
lemma diagonalField_eq_finite_sum_at (w : X → ℕ) {a : CompactOperatorFields X}
    (ha : IsDiagonalField X w a) (x : X) :
    (a x).1 = ∑ i : Fin (w x), (Classical.choose ha i x : ℂ) •
      (standardBasisProjection i).1 := by
  classical
  let f := Classical.choose ha
  obtain ⟨hf, hnorm, hdiag⟩ := Classical.choose_spec ha
  apply standardBasisVector_ext
  intro n
  rw [hdiag]
  simp only [sum_apply, smul_apply,
    standardBasisProjection_apply_basis]
  by_cases hn : n < w x
  · rw [Finset.sum_eq_single (⟨n, hn⟩ : Fin (w x))]
    · simp
    · intro b _ hb
      have hbn : (b : ℕ) ≠ n := fun h ↦ hb (Fin.ext h)
      simp [hbn]
    · simp
  · have hzero : f n x = 0 := le_antisymm
        (le_of_not_gt (fun h ↦ hn (by have := (hf n x).2.mp h; omega))) (hf n x).1
    rw [hzero]
    simp only [Complex.ofReal_zero, zero_smul]
    symm
    apply Finset.sum_eq_zero
    intro b _
    have hbn : (b : ℕ) ≠ n := fun h ↦ hn (h ▸ b.isLt)
    simp [hbn]

-- @node: diagonalField_range_eq_span
/-- If [a satisfies the prescribed diagonal-field condition for w](hyp:ha), then
[at each point x, its operator range is exactly the complex linear span of the first w(x)
standard coordinate vectors](goal). -/
lemma diagonalField_range_eq_span (w : X → ℕ) {a : CompactOperatorFields X}
    (ha : IsDiagonalField X w a) (x : X) :
    LinearMap.range (a x).1.toLinearMap =
      Submodule.span ℂ (Set.range (fun i : Fin (w x) ↦ standardBasisVector i)) := by
  classical
  let f := Classical.choose ha
  obtain ⟨hf, hnorm, hdiag⟩ := Classical.choose_spec ha
  apply le_antisymm
  · rintro y ⟨v, rfl⟩
    change (a x).1 v ∈ _
    rw [diagonalField_eq_finite_sum_at w ha x]
    simp only [sum_apply, smul_apply]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    change InnerProductSpace.rankOne ℂ _ _ v ∈ _
    rw [InnerProductSpace.rankOne_apply]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have hpos : 0 < f i x := (hf i x).2.mpr (by omega)
    have hne : (f i x : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hpos
    refine ⟨(f i x : ℂ)⁻¹ • standardBasisVector i, ?_⟩
    change (a x).1 ((f i x : ℂ)⁻¹ • standardBasisVector i) = _
    rw [map_smul, hdiag, smul_smul, inv_mul_cancel₀ hne, one_smul]

-- @node: diagonalField_range_finrank
/-- If [a satisfies the prescribed diagonal-field condition for w](hyp:ha), then
[at each point x, the complex dimension of its operator range is w(x)](goal). -/
lemma diagonalField_range_finrank (w : X → ℕ) {a : CompactOperatorFields X}
    (ha : IsDiagonalField X w a) (x : X) :
    Module.finrank ℂ (LinearMap.range (a x).1.toLinearMap) = w x := by
  rw [diagonalField_range_eq_span w ha x]
  have hi := standardBasisVector_orthonormal.linearIndependent.comp
    (fun i : Fin (w x) ↦ (i : ℕ)) Fin.val_injective
  simpa only [Function.comp_def, Fintype.card_fin] using finrank_span_eq_card hi

-- @node: diagonalField_closedRangeDimension
/-- If [a satisfies the prescribed diagonal-field condition for w](hyp:ha), then
[at each point x, the closure of its operator range has Hilbert dimension w(x), regarded
as a natural number with infinity allowed](goal). -/
lemma diagonalField_closedRangeDimension (w : X → ℕ) {a : CompactOperatorFields X}
    (ha : IsDiagonalField X w a) (x : X) :
    Helpers.hilbertDimension ((LinearMap.range (a x).1.toLinearMap).topologicalClosure) =
      (w x : ℕ∞) := by
  classical
  have hfinite : FiniteDimensional ℂ (LinearMap.range (a x).1.toLinearMap) := by
    rw [diagonalField_range_eq_span w ha x]
    exact FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have hclosed := (LinearMap.range (a x).1.toLinearMap).closed_of_finiteDimensional
  rw [hclosed.submodule_topologicalClosure_eq]
  simp only [Helpers.hilbertDimension, if_pos hfinite]
  exact congrArg Nat.cast (diagonalField_range_finrank w ha x)

-- @node: fellOne_positive_diagonal_field_prescribed_rank
/-- If [X is nonempty, locally compact, second countable, and Hausdorff](hyp:hX) and
[w is a lower semicontinuous natural-number-valued function that is at least one
everywhere](hyp:hw), then [there exists a positive compact-operator field satisfying the
prescribed diagonal-field condition for w whose closed operator range at every point x
has Hilbert dimension w(x)](goal). -/
lemma fellOne_positive_diagonal_field_prescribed_rank (w : X → ℕ)
    (hX : FellOneSpace X) (hw : FellOneFunction X w) :
    ∃ a : CompactOperatorFields X, Positive a ∧ IsDiagonalField X w a ∧
      ∀ x, Helpers.hilbertDimension
        ((LinearMap.range (a x).1.toLinearMap).topologicalClosure) = (w x : ℕ∞) := by
  obtain ⟨a, hpos, hdiag⟩ := fellOne_positive_diagonal_field_exists X w hX hw
  exact ⟨a, hpos, hdiag, diagonalField_closedRangeDimension w hdiag⟩

-- @node: sandwich_mem_hereditaryAlgebra
/-- For any elements a and c of a possibly nonunital C*-algebra,
[the product a c a belongs to the hereditary algebra associated with a](goal). -/
lemma sandwich_mem_hereditaryAlgebra {A : Type*} [NonUnitalCStarAlgebra A] (a c : A) :
    a * c * a ∈ hereditaryAlgebra a := by
  apply NonUnitalStarSubalgebra.le_topologicalClosure
  exact NonUnitalStarAlgebra.subset_adjoin ℂ _ ⟨c, rfl⟩

-- @node: diagonalField_sandwich_entry
/-- If [a satisfies the prescribed diagonal-field condition for w](hyp:ha), then
[multiplying the field with sole diagonal entry φ in coordinate n on both sides by a
gives the field with sole entry φ times the square of the chosen n-th coefficient of a
in that same coordinate](goal). -/
lemma diagonalField_sandwich_entry (w : X → ℕ) {a : CompactOperatorFields X}
    (ha : IsDiagonalField X w a) (φ : C₀(X, ℝ)) (n : ℕ) :
    a * diagonalEntryField φ n * a =
      diagonalEntryField (φ * Classical.choose ha n * Classical.choose ha n) n := by
  classical
  obtain ⟨hf, hnorm, hdiag⟩ := Classical.choose_spec ha
  ext x : 1
  apply Subtype.ext
  apply standardBasisVector_ext
  intro m
  change (a x).1 ((diagonalEntryField φ n x).1 ((a x).1 (standardBasisVector m))) = _
  rw [hdiag, map_smul, diagonalEntryField_apply_basis]
  by_cases h : n = m
  · subst m
    simp only [ite_true, map_smul, hdiag, diagonalEntryField_apply_basis,
      ZeroAtInftyContinuousMap.mul_apply, smul_smul, Complex.ofReal_mul]
    congr 1
    ring
  · simp [h, diagonalEntryField_apply_basis]

-- @node: diagonalEntryField_range_eq_span
/-- If [the real coefficient φ is nonzero at x](hyp:hφ), then
[the operator at x with sole diagonal entry φ(x) in coordinate n has range equal to the
complex linear span of the n-th standard coordinate vector](goal). -/
lemma diagonalEntryField_range_eq_span (φ : C₀(X, ℝ)) (n : ℕ) (x : X)
    (hφ : φ x ≠ 0) :
    LinearMap.range (diagonalEntryField φ n x).1.toLinearMap =
      Submodule.span ℂ {standardBasisVector n} := by
  apply le_antisymm
  · rintro y ⟨v, rfl⟩
    change (φ x : ℂ) • (InnerProductSpace.rankOne ℂ
      (standardBasisVector n) (standardBasisVector n) v) ∈ _
    rw [InnerProductSpace.rankOne_apply]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_singleton _)))
  · apply Submodule.span_le.mpr
    intro v hv
    obtain rfl := Set.mem_singleton_iff.mp hv
    have hne : (φ x : ℂ) ≠ 0 := by exact_mod_cast hφ
    refine ⟨(φ x : ℂ)⁻¹ • standardBasisVector n, ?_⟩
    change (diagonalEntryField φ n x).1 ((φ x : ℂ)⁻¹ • standardBasisVector n) = _
    rw [map_smul, diagonalEntryField_apply_basis]
    rw [if_pos rfl, smul_smul, inv_mul_cancel₀ hne, one_smul]

-- @node: diagonalEntryField_closedRangeDimension
/-- If [the real coefficient φ is nonzero at x](hyp:hφ), then
[the closure of the range of the operator at x with sole diagonal entry φ(x) in
coordinate n has Hilbert dimension one](goal). -/
lemma diagonalEntryField_closedRangeDimension (φ : C₀(X, ℝ)) (n : ℕ) (x : X)
    (hφ : φ x ≠ 0) :
    Helpers.hilbertDimension
      ((LinearMap.range (diagonalEntryField φ n x).1.toLinearMap).topologicalClosure) = 1 := by
  rw [diagonalEntryField_range_eq_span φ n x hφ]
  have hfinite : FiniteDimensional ℂ (Submodule.span ℂ {standardBasisVector n}) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_singleton _)
  have hclosed := (Submodule.span ℂ {standardBasisVector n}).closed_of_finiteDimensional
  rw [hclosed.submodule_topologicalClosure_eq]
  have hne : standardBasisVector n ≠ 0 := by
    intro hz
    have := standardBasisVector_norm n
    rw [hz, norm_zero] at this
    norm_num at this
  simp only [Helpers.hilbertDimension, if_pos hfinite, finrank_span_singleton hne,
    Nat.cast_one]

-- @node: fellOne_local_rank_one_field
/-- If [X is nonempty, locally compact, second countable, and Hausdorff](hyp:hX),
[w is a lower semicontinuous natural-number-valued function that is at least one
everywhere](hyp:hw), and [a satisfies the prescribed diagonal-field condition for w](hyp:ha),
then [for any point x₀ there exists a positive compact-operator field in the hereditary
algebra associated with a whose closed operator ranges have Hilbert dimension one
throughout some open neighborhood of x₀](goal). -/
lemma fellOne_local_rank_one_field (w : X → ℕ) (hX : FellOneSpace X)
    (hw : FellOneFunction X w) {a : CompactOperatorFields X}
    (ha : IsDiagonalField X w a) (x₀ : X) :
    ∃ b : CompactOperatorFields X, Positive b ∧ b ∈ hereditaryAlgebra a ∧
      ∃ U : Set X, IsOpen U ∧ x₀ ∈ U ∧ ∀ x ∈ U,
        Helpers.hilbertDimension
          ((LinearMap.range (b x).1.toLinearMap).topologicalClosure) = 1 := by
  classical
  have : LocallyCompactSpace X := hX.2.1
  have : T2Space X := hX.2.2.2
  obtain ⟨g, hg1, _, hgc, hgr⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton : IsCompact ({x₀} : Set X)) isClosed_empty (by simp)
  let φ : C₀(X, ℝ) := ⟨g, hgc.is_zero_at_infty⟩
  let f := Classical.choose ha
  have hf := (Classical.choose_spec ha).1
  let c := φ * f 0 * f 0
  have hc (x : X) : 0 ≤ c x :=
    mul_nonneg (mul_nonneg (hgr x).1 (hf 0 x).1) (hf 0 x).1
  refine ⟨diagonalEntryField c 0, diagonalEntryField_positive c hc 0, ?_,
    {x | 0 < φ x}, isOpen_lt continuous_const φ.continuous, ?_, ?_⟩
  · rw [← diagonalField_sandwich_entry w ha φ 0]
    exact sandwich_mem_hereditaryAlgebra a (diagonalEntryField φ 0)
  · change 0 < g x₀
    rw [hg1 (Set.mem_singleton x₀)]
    norm_num
  · intro x hx
    have hpos : 0 < f 0 x := (hf 0 x).2.mpr (hw.1 x)
    exact diagonalEntryField_closedRangeDimension c 0 x
      (ne_of_gt (mul_pos (mul_pos hx hpos) hpos))



end Papers.LiminaryCharacterization20261113
