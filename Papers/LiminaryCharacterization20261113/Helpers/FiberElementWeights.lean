module

public import Papers.LiminaryCharacterization20261113.Helpers.FiberTopology

/-! # Element ranks in the finite diagonal evaluation representations

Restriction to the essential coordinate space preserves represented closed ranges.
This turns the concrete rank-one fields into rank-one representation witnesses.
-/

public section

namespace Papers.LiminaryCharacterization20261113

open Set Helpers
open scoped ZeroAtInfty

variable {X : Type} [TopologicalSpace X]

-- @node: diagonalHereditary_fiberAction_range_map
/-- If [a is positive](hyp:ha) and [a is a diagonal field with nonnegative, geometrically
bounded coefficients positive exactly on the coordinates below w](hyp:hdiag), then
[including the range of b's action on the first w(x) coordinate space into the full
Hilbert space gives exactly the range of b evaluated at x](goal). -/
lemma diagonalHereditary_fiberAction_range_map (w : X → ℕ)
    {a : CompactOperatorFields X} (ha : Positive a) (hdiag : IsDiagonalField X w a)
    (x : X) (b : hereditaryAlgebra a) :
    (LinearMap.range (diagonalHereditary_fiberAction w ha hdiag x b).toLinearMap).map
      (finiteCoordinateSpace (w x)).subtype = LinearMap.range (b.1 x).1.toLinearMap := by
  classical
  ext y
  constructor
  · rintro ⟨z, ⟨v, rfl⟩, rfl⟩
    exact ⟨v.1, rfl⟩
  · rintro ⟨v, rfl⟩
    let P := ∑ i : Fin (w x), (standardBasisProjection i).1
    have hPv : P v ∈ finiteCoordinateSpace (w x) := by
      dsimp [P]
      rw [finiteCoordinateProjection_apply]
      apply Submodule.sum_mem
      intro i _
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    let z : finiteCoordinateSpace (w x) := ⟨P v, hPv⟩
    refine ⟨diagonalHereditary_fiberAction w ha hdiag x b z, ⟨z, rfl⟩, ?_⟩
    exact congrArg (fun T : StandardHilbert →L[ℂ] StandardHilbert ↦ T v)
      (diagonalHereditary_finite_corner w ha hdiag b x).2

-- @node: diagonalHereditary_fiberAction_closedRangeDimension
/-- If [a is positive](hyp:ha) and [a is a diagonal field with nonnegative, geometrically
bounded coefficients positive exactly on the coordinates below w](hyp:hdiag), then
[the dimension of the closed range of b's action restricted to the first w(x) coordinates
equals the dimension of its closed range on the full Hilbert space](goal). -/
lemma diagonalHereditary_fiberAction_closedRangeDimension (w : X → ℕ)
    {a : CompactOperatorFields X} (ha : Positive a) (hdiag : IsDiagonalField X w a)
    (x : X) (b : hereditaryAlgebra a) :
    hilbertDimension ((LinearMap.range
      (diagonalHereditary_fiberAction w ha hdiag x b).toLinearMap).topologicalClosure) =
      hilbertDimension ((LinearMap.range (b.1 x).1.toLinearMap).topologicalClosure) := by
  let V := finiteCoordinateSpace (w x)
  let P := LinearMap.range (diagonalHereditary_fiberAction w ha hdiag x b).toLinearMap
  let Q := LinearMap.range (b.1 x).1.toLinearMap
  have hrange : P.map V.subtype = Q :=
    diagonalHereditary_fiberAction_range_map w ha hdiag x b
  have hclosed := V.isClosedEmbedding_subtype V.closed_of_finiteDimensional
  have hclosure : P.topologicalClosure.map V.subtype = Q.topologicalClosure := by
    apply SetLike.coe_injective
    simp only [Submodule.map_coe, Submodule.topologicalClosure_coe]
    change V.subtype '' closure (P : Set V) = closure (Q : Set StandardHilbert)
    rw [← hclosed.isClosedMap.closure_image_eq_of_continuous continuous_subtype_val]
    exact congrArg closure (congrArg (fun S : Submodule ℂ StandardHilbert ↦
      (S : Set StandardHilbert)) hrange)
  exact hilbertDimension_eq_of_equiv
    ((Submodule.equivMapOfInjective V.subtype Subtype.val_injective P.topologicalClosure).trans
      (LinearEquiv.ofEq _ _ hclosure))

-- @node: diagonalHereditary_fiberPoint_elementWeight
/-- If [a is positive](hyp:ha), [a is a diagonal field with nonnegative, geometrically
bounded coefficients positive exactly on the coordinates below w](hyp:hdiag), and
[w is lower semicontinuous and at least one everywhere](hyp:hw), then [the element weight
of b at the representation class obtained by evaluation at x equals the dimension of
the closed range of the concrete operator b evaluated at x](goal). -/
lemma diagonalHereditary_fiberPoint_elementWeight [T2Space X] [LocallyCompactSpace X]
    (w : X → ℕ) {a : CompactOperatorFields X} (ha : Positive a)
    (hdiag : IsDiagonalField X w a) (hw : FellOneFunction X w)
    (x : X) (b : hereditaryAlgebra a) :
    elementWeight b (diagonalHereditary_fiberPoint w ha hdiag hw x) =
      hilbertDimension ((LinearMap.range (b.1 x).1.toLinearMap).topologicalClosure) :=
  diagonalHereditary_fiberAction_closedRangeDimension w ha hdiag x b

-- @node: diagonalEntryField_star_mul_self
/-- [The adjoint of a single-coordinate field with real coefficient function f multiplied
by that field equals the field on the same coordinate with coefficient f squared
pointwise](goal). -/
lemma diagonalEntryField_star_mul_self (f : C₀(X, ℝ)) (n : ℕ) :
    star (diagonalEntryField f n) * diagonalEntryField f n =
      diagonalEntryField (f * f) n := by
  ext x : 1
  apply Subtype.ext
  change star ((f x : ℂ) • (standardBasisProjection n).1) *
    ((f x : ℂ) • (standardBasisProjection n).1) =
      ((f x * f x : ℝ) : ℂ) • (standardBasisProjection n).1
  rw [star_smul, smul_mul_smul_comm]
  have hp := congrArg Subtype.val (standardBasisProjection_star_mul_self n)
  change star (standardBasisProjection n).1 * (standardBasisProjection n).1 =
    (standardBasisProjection n).1 at hp
  rw [hp]
  simp only [Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]

-- @node: diagonalHereditary_local_rank_one_evaluations
/-- If [X is nonempty, locally compact, second countable, and Hausdorff](hyp:hX),
[w is lower semicontinuous and at least one everywhere](hyp:hw), [a is positive](hyp:ha),
and [a is a diagonal field with nonnegative, geometrically bounded coefficients positive
exactly on the coordinates below w](hyp:hdiag), then [there is a positive element b in
the hereditary algebra generated by a and an open neighborhood of x₀ on which b has
element weight one in every evaluation representation](goal).

Positivity is witnessed by an adjoint square in the algebra. -/
lemma diagonalHereditary_local_rank_one_evaluations [T2Space X] [LocallyCompactSpace X]
    (w : X → ℕ)
    (hX : FellOneSpace X) (hw : FellOneFunction X w)
    {a : CompactOperatorFields X} (ha : Positive a) (hdiag : IsDiagonalField X w a)
    (x₀ : X) :
    ∃ b : hereditaryAlgebra a, Positive b ∧ ∃ U : Set X, IsOpen U ∧ x₀ ∈ U ∧
      ∀ x ∈ U, elementWeight b (diagonalHereditary_fiberPoint w ha hdiag hw x) = 1 := by
  classical
  have : LocallyCompactSpace X := hX.2.1
  have : T2Space X := hX.2.2.2
  obtain ⟨g, hg1, _, hgc, hgr⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton : IsCompact ({x₀} : Set X)) isClosed_empty (by simp)
  let φ : C₀(X, ℝ) := ⟨g, hgc.is_zero_at_infty⟩
  let f := Classical.choose hdiag
  let c := φ * f 0 * f 0
  have hc (x : X) (hx : 0 < φ x) : 0 < c x := by
    have hf : 0 < f 0 x := ((Classical.choose_spec hdiag).1 0 x).2.mpr (hw.1 x)
    exact mul_pos (mul_pos hx hf) hf
  let d : hereditaryAlgebra a := ⟨diagonalEntryField c 0, by
    rw [← diagonalField_sandwich_entry w hdiag φ 0]
    exact sandwich_mem_hereditaryAlgebra a (diagonalEntryField φ 0)⟩
  let b := star d * d
  have hb : Positive b := by
    let := CStarAlgebra.spectralOrder (hereditaryAlgebra a)
    let := CStarAlgebra.spectralOrderedRing (hereditaryAlgebra a)
    exact star_mul_self_nonneg d
  have hfield : (b : CompactOperatorFields X) = diagonalEntryField (c * c) 0 :=
    diagonalEntryField_star_mul_self c 0
  refine ⟨b, hb, {x | 0 < φ x}, isOpen_lt continuous_const φ.continuous, ?_, ?_⟩
  · change 0 < g x₀
    rw [hg1 (Set.mem_singleton x₀)]
    norm_num
  · intro x hx
    rw [diagonalHereditary_fiberPoint_elementWeight w ha hdiag hw, hfield]
    exact diagonalEntryField_closedRangeDimension (c * c) 0 x
      (ne_of_gt (mul_pos (hc x hx) (hc x hx)))

end Papers.LiminaryCharacterization20261113
