module

public import Papers.LiminaryCharacterization20261113.Helpers.FiberSupport

/-! # Full finite matrix corners in the hereditary diagonal fibers

The support bounds and the local matrix-unit lifts identify evaluation onto the whole
finite matrix corner. Every corner operator admits a lift supported in any prescribed
neighborhood of the evaluation point.
-/

public section

namespace Papers.LiminaryCharacterization20261113

open Set Helpers
open scoped ZeroAtInfty

-- @node: finiteCoordinateProjection_apply
/-- [Projecting a vector onto the first N standard coordinates gives the sum of those
coordinate vectors weighted by the vector's corresponding inner products](goal). -/
lemma finiteCoordinateProjection_apply (N : ℕ) (v : StandardHilbert) :
    (∑ i : Fin N, (standardBasisProjection i).1) v =
      ∑ i : Fin N, inner ℂ (standardBasisVector i) v • standardBasisVector i := by
  classical
  simp only [sum_apply, standardBasisProjection, InnerProductSpace.rankOne_apply]

-- @node: finiteCorner_matrix_expansion
/-- If [projection onto the first N coordinates leaves the output of T unchanged](hyp:hleft)
and [projecting the input leaves T unchanged](hyp:hright), then [T equals the sum of the
first N by N standard matrix units weighted by its matrix coefficients](goal). -/
lemma finiteCorner_matrix_expansion (N : ℕ) (T : StandardHilbert →L[ℂ] StandardHilbert)
    (hleft : (∑ i : Fin N, (standardBasisProjection i).1) * T = T)
    (hright : T * (∑ i : Fin N, (standardBasisProjection i).1) = T) :
    T = ∑ i : Fin N, ∑ j : Fin N,
      inner ℂ (standardBasisVector i) (T (standardBasisVector j)) •
        (standardMatrixUnit i j).1 := by
  classical
  apply standardBasisVector_ext
  intro n
  have hL := congrArg (fun S : StandardHilbert →L[ℂ] StandardHilbert ↦
    S (standardBasisVector n)) hleft
  have hR := congrArg (fun S : StandardHilbert →L[ℂ] StandardHilbert ↦
    S (standardBasisVector n)) hright
  change T ((∑ i : Fin N, (standardBasisProjection i).1) (standardBasisVector n)) =
    T (standardBasisVector n) at hR
  rw [finiteCoordinateProjection_apply_basis] at hR
  by_cases hn : n < N
  · let k : Fin N := ⟨n, hn⟩
    change (∑ i : Fin N, (standardBasisProjection i).1) (T (standardBasisVector n)) =
      T (standardBasisVector n) at hL
    rw [← hL, finiteCoordinateProjection_apply]
    simp only [sum_apply, smul_apply, standardMatrixUnit_apply_basis]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single k]
    · simp [k]
    · intro j _ hj
      have hjn : (j : ℕ) ≠ n := fun h ↦ hj (Fin.ext h)
      simp [hjn]
    · simp
  · rw [if_neg hn, map_zero] at hR
    rw [← hR]
    simp only [sum_apply, smul_apply, standardMatrixUnit_apply_basis]
    symm
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    have hjn : (j : ℕ) ≠ n := fun h ↦ hn (h ▸ j.isLt)
    simp [hjn]

variable {X : Type} [TopologicalSpace X]

-- @node: diagonalHereditary_matrix_expansion
/-- If [a is positive](hyp:ha) and [a is a diagonal field with nonnegative coefficients
positive exactly on the coordinates below w and bounded by the prescribed geometric
decay](hyp:hdiag), then [the value at x of any element b of the hereditary algebra generated
by a equals the sum of the first w(x) by w(x) matrix units weighted by its coefficients](goal). -/
lemma diagonalHereditary_matrix_expansion (w : X → ℕ) {a : CompactOperatorFields X}
    (ha : Positive a) (hdiag : IsDiagonalField X w a) (b : hereditaryAlgebra a) (x : X) :
    (b.1 x).1 = ∑ i : Fin (w x), ∑ j : Fin (w x),
      inner ℂ (standardBasisVector i) ((b.1 x).1 (standardBasisVector j)) •
        (standardMatrixUnit i j).1 := by
  obtain ⟨hleft, hright⟩ := diagonalHereditary_finite_corner w ha hdiag b x
  exact finiteCorner_matrix_expansion (w x) (b.1 x).1 hleft hright

-- @node: diagonalHereditary_local_corner_lift
/-- Suppose [a is a diagonal field with nonnegative, geometrically bounded coefficients
positive exactly on the coordinates below w](hyp:hdiag), [w is lower semicontinuous](hyp:hw),
[projection onto the first w(x) coordinates leaves the output of T unchanged](hyp:hleft),
and [projecting the input leaves T unchanged](hyp:hright). If [U is open](hyp:hU) and
[x belongs to U](hyp:hx), then [there is an element of the hereditary algebra generated
by a whose value at x is T and whose value outside U is zero](goal). -/
lemma diagonalHereditary_local_corner_lift [T2Space X] [LocallyCompactSpace X]
    (w : X → ℕ) {a : CompactOperatorFields X} (hdiag : IsDiagonalField X w a)
    (hw : LowerSemicontinuous w) (x : X) (T : StandardHilbert →L[ℂ] StandardHilbert)
    (hleft : (∑ i : Fin (w x), (standardBasisProjection i).1) * T = T)
    (hright : T * (∑ i : Fin (w x), (standardBasisProjection i).1) = T)
    (U : Set X) (hU : IsOpen U) (hx : x ∈ U) :
    ∃ b : hereditaryAlgebra a, (b.1 x).1 = T ∧ ∀ y, y ∉ U → b.1 y = 0 := by
  classical
  let M : Matrix (Fin (w x)) (Fin (w x)) ℂ :=
    fun i j ↦ inner ℂ (standardBasisVector i) (T (standardBasisVector j))
  obtain ⟨b, hb, hs⟩ := diagonalHereditary_local_matrix w hdiag hw x M U hU hx
  refine ⟨b, ?_, hs⟩
  calc
    (b.1 x).1 = (∑ i : Fin (w x), ∑ j : Fin (w x), M i j •
        standardMatrixUnit i j).1 := congrArg Subtype.val hb
    _ = ∑ i : Fin (w x), ∑ j : Fin (w x), M i j •
        (standardMatrixUnit i j).1 := by simp
    _ = T := (finiteCorner_matrix_expansion (w x) T hleft hright).symm

-- @node: diagonalHereditary_eval_range_eq_corner
/-- If [a is positive](hyp:ha), [a is a diagonal field with nonnegative, geometrically
bounded coefficients positive exactly on the coordinates below w](hyp:hdiag), and
[w is lower semicontinuous](hyp:hw), then [the values at x of elements of the hereditary
algebra generated by a are exactly the operators unchanged by projection onto the first
w(x) coordinates on both their input and output](goal). -/
lemma diagonalHereditary_eval_range_eq_corner [T2Space X] [LocallyCompactSpace X]
    (w : X → ℕ) {a : CompactOperatorFields X} (ha : Positive a)
    (hdiag : IsDiagonalField X w a) (hw : LowerSemicontinuous w) (x : X) :
    Set.range (fun b : hereditaryAlgebra a ↦ (b.1 x).1) =
      {T | (∑ i : Fin (w x), (standardBasisProjection i).1) * T = T ∧
        T * (∑ i : Fin (w x), (standardBasisProjection i).1) = T} := by
  ext T
  constructor
  · rintro ⟨b, rfl⟩
    exact diagonalHereditary_finite_corner w ha hdiag b x
  · rintro ⟨hleft, hright⟩
    obtain ⟨b, hb, _⟩ := diagonalHereditary_local_corner_lift w hdiag hw x T hleft hright
      Set.univ isOpen_univ (Set.mem_univ x)
    exact ⟨b, hb⟩

-- @node: finiteCoordinateSpan_exists_nonzero_coefficient
/-- If [v lies in the span of the first N standard coordinate vectors](hyp:hv) and
[v is nonzero](hyp:hne), then [its inner product with at least one of those coordinate
vectors is nonzero](goal). -/
lemma finiteCoordinateSpan_exists_nonzero_coefficient (N : ℕ) {v : StandardHilbert}
    (hv : v ∈ Submodule.span ℂ (Set.range (fun i : Fin N ↦ standardBasisVector i)))
    (hne : v ≠ 0) : ∃ j : Fin N, inner ℂ (standardBasisVector j) v ≠ 0 := by
  classical
  by_contra h
  push Not at h
  have hproj := finiteCoordinateProjection_apply_of_mem_span N hv
  rw [finiteCoordinateProjection_apply] at hproj
  simp only [h, zero_smul, Finset.sum_const_zero] at hproj
  exact hne hproj.symm

-- @node: diagonalHereditary_fiber_irreducible
/-- Suppose [a is a diagonal field with nonnegative, geometrically bounded coefficients
positive exactly on the coordinates below w](hyp:hdiag), [w is lower semicontinuous](hyp:hw),
[W is a linear subspace of the span of the first w(x) coordinate vectors](hyp:hW), and
[every element of the hereditary algebra generated by a maps W into itself when evaluated
at x](hyp:hinvariant). Then [W is either zero or the whole span of those coordinate
vectors](goal).

No closedness assumption on W is needed. -/
lemma diagonalHereditary_fiber_irreducible [T2Space X] [LocallyCompactSpace X]
    (w : X → ℕ) {a : CompactOperatorFields X} (hdiag : IsDiagonalField X w a)
    (hw : LowerSemicontinuous w) (x : X) (W : Submodule ℂ StandardHilbert)
    (hW : W ≤ Submodule.span ℂ (Set.range (fun i : Fin (w x) ↦ standardBasisVector i)))
    (hinvariant : ∀ (b : hereditaryAlgebra a) (v : StandardHilbert),
      v ∈ W → (b.1 x).1 v ∈ W) :
    W = ⊥ ∨ W = Submodule.span ℂ (Set.range (fun i : Fin (w x) ↦ standardBasisVector i)) := by
  classical
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  right
  apply le_antisymm hW
  obtain ⟨v, hv, hne⟩ := W.ne_bot_iff.mp hbot
  obtain ⟨j, hj⟩ := finiteCoordinateSpan_exists_nonzero_coefficient (w x) (hW hv) hne
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  change standardBasisVector (i : ℕ) ∈ W
  obtain ⟨b, hb⟩ := diagonalHereditary_eval_matrixUnit w hdiag hw x i j i.isLt j.isLt
  have hmem : inner ℂ (standardBasisVector j) v • standardBasisVector i ∈ W := by
    have h := hinvariant b v hv
    rw [hb] at h
    exact h
  have hscaled := W.smul_mem (inner ℂ (standardBasisVector j) v)⁻¹ hmem
  simpa only [smul_smul, inv_mul_cancel₀ hj, one_smul] using hscaled

-- @node: diagonalHereditary_fiber_nondegenerate
/-- If [a is positive](hyp:ha), [a is a diagonal field with nonnegative, geometrically
bounded coefficients positive exactly on the coordinates below w](hyp:hdiag), and
[w is lower semicontinuous](hyp:hw), then [the closed linear span of all vectors obtained
by applying hereditary algebra elements evaluated at x is precisely the span of the first
w(x) standard coordinate vectors](goal). -/
lemma diagonalHereditary_fiber_nondegenerate [T2Space X] [LocallyCompactSpace X]
    (w : X → ℕ) {a : CompactOperatorFields X} (ha : Positive a)
    (hdiag : IsDiagonalField X w a) (hw : LowerSemicontinuous w) (x : X) :
    (Submodule.span ℂ (Set.range (fun p : hereditaryAlgebra a × StandardHilbert ↦
      (p.1.1 x).1 p.2))).topologicalClosure =
      Submodule.span ℂ (Set.range (fun i : Fin (w x) ↦ standardBasisVector i)) := by
  classical
  let V := Submodule.span ℂ (Set.range (fun i : Fin (w x) ↦ standardBasisVector i))
  have hfinite : FiniteDimensional ℂ V :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  apply le_antisymm
  · apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro _ ⟨⟨b, v⟩, rfl⟩
      exact diagonalHereditary_range_le_span w ha hdiag b x ⟨v, rfl⟩
    · exact V.closed_of_finiteDimensional
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    obtain ⟨b, hb⟩ := diagonalHereditary_eval_matrixUnit w hdiag hw x i i i.isLt i.isLt
    apply Submodule.le_topologicalClosure
    apply Submodule.subset_span
    refine ⟨(b, standardBasisVector i), ?_⟩
    change (b.1 x).1 (standardBasisVector i) = standardBasisVector i
    rw [hb, standardMatrixUnit_apply_basis, if_pos rfl]

end Papers.LiminaryCharacterization20261113
