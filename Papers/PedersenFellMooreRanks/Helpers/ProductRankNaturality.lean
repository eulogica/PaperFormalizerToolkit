module
public import Papers.PedersenFellMooreRanks.Helpers.ProductTensorTrivial
public import Papers.PedersenFellMooreRanks.Helpers.ProductsData
public import Papers.PedersenFellMooreRanks.Helpers.CitedGroupAlgebras
public import Papers.PedersenFellMooreRanks.Helpers.MaximalTensorSlice
public import Papers.PedersenFellMooreRanks.Helpers.TensorOperatorRanks

/-!
# Operator-rank naturality for the canonical group-product identifications

The Choi tensor-representation formula gives multiplicativity of positive-element ranks.
The scalar slice determined by the trivial representation preserves ranks on the corresponding
coordinate slice of the dual. General product elements are handled by the dense tensor span.
-/

@[expose] public section

universe u
namespace Papers.PedersenFellMooreRanks
open scoped TensorProduct
variable (G L : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  [LocallyCompactSpace L] [T2Space L]

/-- For [a locally compact Hausdorff group](hyp:G), the [group-to-algebra dual
homeomorphism](goal) sends each irreducible unitary representation class to the class of
its integrated representation of the full group C-star algebra. -/
noncomputable def productFactorAlgebraDualEquiv :=
  Classical.choose (groupAlgebraDualEquivalence_exists G)

/-- [The integrated representation of an irreducible unitary group representation is
irreducible, and its class is the image of the original class under the group-to-algebra
dual homeomorphism](goal). -/
lemma productFactorAlgebraDualEquiv_spec (π : GroupIrreducibleRepresentation G) :
    ∃ hπ : (groupIntegratedRepresentation G π.1).IsIrreducible,
      productFactorAlgebraDualEquiv G (Quotient.mk _ π) =
        Quotient.mk _ ⟨groupIntegratedRepresentation G π.1, hπ⟩ :=
  Classical.choose_spec (groupAlgebraDualEquivalence_exists G) π

/-- For [a locally compact Hausdorff group G](hyp:G) and [another such group L](hyp:L), assuming
[at least one group is Moore, or second countable and type I](hyp:h), the [product algebra-dual
homeomorphism](goal) identifies the dual of the full group C-star algebra of the direct product
with the product of the two algebra duals, using the group-dual identifications. -/
noncomputable def productAlgebraDualHomeomorphism
    (h : IsMooreOrCountableTypeI G ∨ IsMooreOrCountableTypeI L) :=
  (productFactorAlgebraDualEquiv (G × L)).symm.trans
    ((productDualHomeomorphism G L h).trans
      ((productFactorAlgebraDualEquiv G).prodCongr (productFactorAlgebraDualEquiv L)))

/-- For [locally compact Hausdorff groups G](hyp:G) and [L](hyp:L), and elements
[a of the first full group C-star algebra](hyp:a) and [b of the second](hyp:b), their
[product tensor element](goal) is the image of their elementary tensor in the full group
C-star algebra of the direct product under the inverse canonical tensor isomorphism. -/
noncomputable def productTensorElement (a : GroupAlgebra G) (b : GroupAlgebra L) :
    GroupAlgebra (G × L) :=
  (productGroupAlgebraIso G L).symm (maximalCStarTensorProductElementary a b)

/-- If [an element of the first group algebra is positive](hyp:ha) and
[an element of the second is positive](hyp:hb), then [their product tensor element is
positive in the group algebra of the direct product](goal). -/
lemma productTensorElement_positive {a : GroupAlgebra G} {b : GroupAlgebra L}
    (ha : IsPositive (GroupAlgebra G) a) (hb : IsPositive (GroupAlgebra L) b) :
    IsPositive (GroupAlgebra (G × L)) (productTensorElement G L a b) := by
  obtain ⟨a, rfl⟩ := ha
  obtain ⟨b, rfl⟩ := hb
  refine ⟨productTensorElement G L a b, ?_⟩
  dsimp [productTensorElement, maximalCStarTensorProductElementary]
  rw [MaximalCStarTensorProductData.elementary_mul,
    MaximalCStarTensorProductData.elementary_star, map_mul, map_star]

/-- For a representation on a finite-dimensional complex Hilbert space,
[the closed-range dimension of an algebra element equals the complex dimension of the
range of its representing operator, viewed as an extended natural number](goal). -/
lemma productClosedRangeDimension_finrank {A : Type u} [NonUnitalCStarAlgebra A]
    (π : HilbertRepresentation.{u, u} A) [FiniteDimensional ℂ π.H] (a : A) :
    π.closedRangeDimension a = (Module.finrank ℂ (LinearMap.range (π.ρ a).toLinearMap) : ℕ∞) := by
  classical
  have hclosed := (LinearMap.range (π.ρ a).toLinearMap).closed_of_finiteDimensional
  rw [HilbertRepresentation.closedRangeDimension, hclosed.submodule_topologicalClosure_eq]
  rw [HilbertRepresentation.hilbertDimension, if_pos (inferInstance : FiniteDimensional ℂ _)]

/-- For two unitary group representations on finite-dimensional complex Hilbert spaces,
[the closed-range dimension of a product tensor element in the integrated tensor
representation equals the product of the closed-range dimensions of its two factors in
their integrated representations](goal). -/
lemma productClosedRangeDimension_tensor
    (π : GroupUnitaryRepresentation G) (σ : GroupUnitaryRepresentation L)
    [FiniteDimensional ℂ π.H] [FiniteDimensional ℂ σ.H]
    (a : GroupAlgebra G) (b : GroupAlgebra L) :
    (groupIntegratedRepresentation (G × L) (tensorGroupRepresentation G L π σ)).closedRangeDimension
      (productTensorElement G L a b) =
      (groupIntegratedRepresentation G π).closedRangeDimension a *
        (groupIntegratedRepresentation L σ).closedRangeDimension b := by
  let : CompleteSpace (π.H ⊗[ℂ] σ.H) := FiniteDimensional.complete ℂ _
  let : FiniteDimensional ℂ (TensorHilbert G L π σ) :=
    (completeHilbertEquiv (π.H ⊗[ℂ] σ.H)).symm.finiteDimensional
  let : FiniteDimensional ℂ (groupIntegratedRepresentation (G × L)
      (tensorGroupRepresentation G L π σ)).H := by
    change FiniteDimensional ℂ (TensorHilbert G L π σ)
    infer_instance
  let : FiniteDimensional ℂ (groupIntegratedRepresentation G π).H := by
    change FiniteDimensional ℂ π.H
    infer_instance
  let : FiniteDimensional ℂ (groupIntegratedRepresentation L σ).H := by
    change FiniteDimensional ℂ σ.H
    infer_instance
  rw [productClosedRangeDimension_finrank, productClosedRangeDimension_finrank,
    productClosedRangeDimension_finrank]
  change (Module.finrank ℂ (LinearMap.range
    ((groupIntegratedRepresentation (G × L) (tensorGroupRepresentation G L π σ)).ρ
      (productTensorElement G L a b)).toLinearMap) : ℕ∞) = _
  calc
    _ = (Module.finrank ℂ (LinearMap.range (TensorProduct.mapL
      (show π.H →L[ℂ] π.H from (groupIntegratedRepresentation G π).ρ a)
      (show σ.H →L[ℂ] σ.H from (groupIntegratedRepresentation L σ).ρ b)).completion.toLinearMap) :
        ℕ∞) := congrArg (fun T : TensorHilbert G L π σ →L[ℂ] TensorHilbert G L π σ ↦
          (Module.finrank ℂ (LinearMap.range T.toLinearMap) : ℕ∞))
            (productGroupAlgebraIso_tensor_spec G L π σ a b)
    _ = _ := by rw [finrank_range_completedTensorMap, Nat.cast_mul]; rfl

/-- If [one of the two groups is Moore, or second countable and type I](hyp:h), then [the tensor
product of any two irreducible unitary representations is irreducible, as are its integrated
representation and the two integrated factor representations, and the product algebra-dual
homeomorphism sends the integrated tensor class to the pair of integrated factor classes](goal).
-/
lemma productAlgebraDual_tensor_class (h : IsMooreOrCountableTypeI G ∨ IsMooreOrCountableTypeI L)
    (π : GroupIrreducibleRepresentation G) (σ : GroupIrreducibleRepresentation L) :
    ∃ _hR : (tensorGroupRepresentation G L π.1 σ.1).IsIrreducible,
      ∃ hRI : (groupIntegratedRepresentation (G × L)
        (tensorGroupRepresentation G L π.1 σ.1)).IsIrreducible,
      ∃ hπI : (groupIntegratedRepresentation G π.1).IsIrreducible,
      ∃ hσI : (groupIntegratedRepresentation L σ.1).IsIrreducible,
      productAlgebraDualHomeomorphism G L h
        (Quotient.mk _ ⟨groupIntegratedRepresentation (G × L)
          (tensorGroupRepresentation G L π.1 σ.1), hRI⟩) =
        (Quotient.mk _ ⟨groupIntegratedRepresentation G π.1, hπI⟩,
          Quotient.mk _ ⟨groupIntegratedRepresentation L σ.1, hσI⟩) := by
  obtain ⟨hR, hmap⟩ := Classical.choose_spec (choi_productDual_exists G L h) π σ
  change productDualHomeomorphism G L h
    (Quotient.mk _ ⟨tensorGroupRepresentation G L π.1 σ.1, hR⟩) =
      (Quotient.mk _ π, Quotient.mk _ σ) at hmap
  obtain ⟨hRI, heRI⟩ := productFactorAlgebraDualEquiv_spec (G × L)
    ⟨tensorGroupRepresentation G L π.1 σ.1, hR⟩
  obtain ⟨hπI, heπI⟩ := productFactorAlgebraDualEquiv_spec G π
  obtain ⟨hσI, heσI⟩ := productFactorAlgebraDualEquiv_spec L σ
  refine ⟨hR, hRI, hπI, hσI, ?_⟩
  change ((productFactorAlgebraDualEquiv G).prodCongr (productFactorAlgebraDualEquiv L))
    ((productDualHomeomorphism G L h) ((productFactorAlgebraDualEquiv (G × L)).symm _)) = _
  rw [← heRI, Homeomorph.symm_apply_apply, hmap]
  exact Prod.ext heπI heσI


/-- Assume [one factor group is Moore, or second countable and type I](hyp:h), [the first group
has only finite-dimensional irreducible representations](hyp:hG), [the second has the same
property](hyp:hL), and the full group C-star algebras of [the first group](hyp:hA), [the second
group](hyp:hB), and [their direct product](hyp:hC) are separable and type I. For [a positive
element of the first algebra](hyp:ha) and [a positive element of the second](hyp:hb), [the weight
of their product tensor element at any product dual point equals the product of their weights at
the corresponding factor dual points](goal). -/
lemma productAlgebraTensor_weight (h : IsMooreOrCountableTypeI G ∨ IsMooreOrCountableTypeI L)
    (hG : IsMooreGroup G) (hL : IsMooreGroup L)
    (hA : Assumptions.pin_26 (GroupAlgebra G))
    (hB : Assumptions.pin_26 (GroupAlgebra L))
    (hC : Assumptions.pin_26 (GroupAlgebra (G × L)))
    (a : GroupAlgebra G) (b : GroupAlgebra L)
    (ha : IsPositive (GroupAlgebra G) a) (hb : IsPositive (GroupAlgebra L) b)
    (z : AlgebraDual.{u, u} (GroupAlgebra (G × L))) :
    positiveElementWeight (GroupAlgebra (G × L)) hC (productTensorElement G L a b)
      (productTensorElement_positive G L ha hb) z =
      positiveElementWeight (GroupAlgebra G) hA a ha
        (productAlgebraDualHomeomorphism G L h z).1 *
      positiveElementWeight (GroupAlgebra L) hB b hb
        (productAlgebraDualHomeomorphism G L h z).2 := by
  let e := productAlgebraDualHomeomorphism G L h
  let x := (productFactorAlgebraDualEquiv G).symm (e z).1
  let y := (productFactorAlgebraDualEquiv L).symm (e z).2
  let π : GroupIrreducibleRepresentation G := Quotient.out x
  let σ : GroupIrreducibleRepresentation L := Quotient.out y
  let : FiniteDimensional ℂ π.1.H := hG π
  let : FiniteDimensional ℂ σ.1.H := hL σ
  obtain ⟨hR, hRI, hπI, hσI, hext⟩ := productAlgebraDual_tensor_class G L h π σ
  have hπclass : Quotient.mk _ ⟨groupIntegratedRepresentation G π.1, hπI⟩ = (e z).1 := by
    obtain ⟨_, hπ⟩ := productFactorAlgebraDualEquiv_spec G π
    refine hπ.symm.trans ?_
    change productFactorAlgebraDualEquiv G (Quotient.mk _ (Quotient.out x)) = _
    rw [Quotient.out_eq]
    exact (productFactorAlgebraDualEquiv G).apply_symm_apply _
  have hσclass : Quotient.mk _ ⟨groupIntegratedRepresentation L σ.1, hσI⟩ = (e z).2 := by
    obtain ⟨_, hσ⟩ := productFactorAlgebraDualEquiv_spec L σ
    refine hσ.symm.trans ?_
    change productFactorAlgebraDualEquiv L (Quotient.mk _ (Quotient.out y)) = _
    rw [Quotient.out_eq]
    exact (productFactorAlgebraDualEquiv L).apply_symm_apply _
  have hz : z = Quotient.mk _ ⟨groupIntegratedRepresentation (G × L)
      (tensorGroupRepresentation G L π.1 σ.1), hRI⟩ := by
    apply e.injective
    exact (hext.trans (Prod.ext hπclass hσclass)).symm
  calc
    _ = (groupIntegratedRepresentation (G × L)
        (tensorGroupRepresentation G L π.1 σ.1)).closedRangeDimension
          (productTensorElement G L a b) := by
      rw [hz]
      exact positiveElementWeight_eq _ _ _ _ _
    _ = (groupIntegratedRepresentation G π.1).closedRangeDimension a *
        (groupIntegratedRepresentation L σ.1).closedRangeDimension b :=
      productClosedRangeDimension_tensor G L π.1 σ.1 a b
    _ = _ := by
      rw [← positiveElementWeight_eq (GroupAlgebra G) hA a ha
        ⟨groupIntegratedRepresentation G π.1, hπI⟩,
        ← positiveElementWeight_eq (GroupAlgebra L) hB b hb
        ⟨groupIntegratedRepresentation L σ.1, hσI⟩, hπclass, hσclass]

end Papers.PedersenFellMooreRanks

namespace Papers.PedersenFellMooreRanks
open scoped TensorProduct
variable (G L : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  [LocallyCompactSpace L] [T2Space L]

/-- For [locally compact Hausdorff groups G](hyp:G) and [L](hyp:L), the [trivial-character
tensor slice](goal) is the complex-linear star algebra homomorphism from the maximal tensor
product of their full group C-star algebras to the first algebra that evaluates the second
factor at its trivial character. -/
noncomputable def productTensorTrivialSlice :
    MaximalCStarTensorProduct (A := GroupAlgebra G) (B := GroupAlgebra L) →⋆ₙₐ[ℂ]
      GroupAlgebra G := Classical.choose (maximalTensorSlice_exists (productTrivialCharacter L))

/-- [The trivial-character tensor slice of an elementary tensor equals its first factor
multiplied by the value of the trivial character on its second factor](goal). -/
lemma productTensorTrivialSlice_spec (a : GroupAlgebra G) (b : GroupAlgebra L) :
    productTensorTrivialSlice G L (maximalCStarTensorProductElementary a b) =
      productTrivialCharacter L b • a :=
  Classical.choose_spec (maximalTensorSlice_exists (productTrivialCharacter L)) a b

/-- For [locally compact Hausdorff groups G](hyp:G) and [L](hyp:L), the [trivial slice of
the product group algebra](goal) is the complex-linear star algebra homomorphism to the
first group algebra obtained by applying the canonical tensor isomorphism and then
evaluating the second tensor factor at its trivial character. -/
noncomputable def productTrivialSlice : GroupAlgebra (G × L) →⋆ₙₐ[ℂ] GroupAlgebra G :=
  (productTensorTrivialSlice G L).comp (productGroupAlgebraIso G L).toNonUnitalStarAlgHom

-- keep: Preserve the verified public productTrivialSlice_tensor interface in ProductRankNaturality from the existing proof snapshot. It currently has no caller in this run; keeping its exact statement and proof maintains the reusable compatibility API requested for this formalization.
/-- [The trivial slice of a product tensor element equals its first factor multiplied by
the trivial character of its second factor](goal). -/
lemma productTrivialSlice_tensor (a : GroupAlgebra G) (b : GroupAlgebra L) :
    productTrivialSlice G L (productTensorElement G L a b) = productTrivialCharacter L b • a := by
  change productTensorTrivialSlice G L ((productGroupAlgebraIso G L)
    ((productGroupAlgebraIso G L).symm _)) = _
  rw [StarAlgEquiv.apply_symm_apply]
  exact productTensorTrivialSlice_spec G L a b

/-- For a unitary representation of the first group on a finite-dimensional Hilbert space,
[conjugating the operator of a product tensor element in its tensor product with the trivial
representation by the canonical Hilbert-space identification gives the first integrated
representation applied to the first element scaled by the trivial character of the
second](goal). -/
lemma productTrivialSlice_conjugate_tensor (π : GroupUnitaryRepresentation G)
    [FiniteDimensional ℂ π.H] (x : GroupAlgebra G) (y : GroupAlgebra L) :
    (tensorTrivialHilbertEquiv π.H).conjStarAlgEquiv
      (show TensorHilbert G L π (productTrivialRepresentation L) →L[ℂ]
        TensorHilbert G L π (productTrivialRepresentation L) from
        (groupIntegratedRepresentation (G × L)
          (tensorGroupRepresentation G L π (productTrivialRepresentation L))).ρ
            (productTensorElement G L x y)) =
      (show π.H →L[ℂ] π.H from (groupIntegratedRepresentation G π).ρ
        (productTrivialCharacter L y • x)) := by
  let U := tensorTrivialHilbertEquiv π.H
  refine (congrArg U.conjStarAlgEquiv
    (productGroupAlgebraIso_tensor_spec G L π (productTrivialRepresentation L) x y)).trans ?_
  rw [productTrivialCharacter_operator]
  apply ContinuousLinearMap.ext
  intro v
  change U ((TensorProduct.mapL
    (show π.H →L[ℂ] π.H from (groupIntegratedRepresentation G π).ρ x)
    (productTrivialCharacter L y • (1 : ProductTrivialHilbert.{u} →L[ℂ]
      ProductTrivialHilbert.{u}))).completion (U.symm v)) = _
  rw [tensorTrivialHilbertEquiv_map, U.apply_symm_apply]
  exact (congrArg (fun T : π.H →L[ℂ] π.H ↦ T v)
    (map_smul (groupIntegratedRepresentation G π).ρ (productTrivialCharacter L y) x)).symm

/-- For a unitary representation of the first group on a finite-dimensional Hilbert space,
[conjugating the operator of any product group-algebra element in its tensor product with
the trivial representation by the canonical Hilbert-space identification gives the first
integrated representation applied to the trivial slice of that element](goal). -/
lemma productTrivialSlice_conjugate (π : GroupUnitaryRepresentation G)
    [FiniteDimensional ℂ π.H] (a : GroupAlgebra (G × L)) :
    (tensorTrivialHilbertEquiv π.H).conjStarAlgEquiv
      (show TensorHilbert G L π (productTrivialRepresentation L) →L[ℂ]
        TensorHilbert G L π (productTrivialRepresentation L) from
        (groupIntegratedRepresentation (G × L)
          (tensorGroupRepresentation G L π (productTrivialRepresentation L))).ρ a) =
      (show π.H →L[ℂ] π.H from (groupIntegratedRepresentation G π).ρ
        (productTrivialSlice G L a)) := by
  let P := groupIntegratedRepresentation (G × L)
    (tensorGroupRepresentation G L π (productTrivialRepresentation L))
  let U := tensorTrivialHilbertEquiv π.H
  let F : MaximalCStarTensorProduct (A := GroupAlgebra G) (B := GroupAlgebra L) →⋆ₙₐ[ℂ]
      (π.H →L[ℂ] π.H) :=
    U.conjStarAlgEquiv.toNonUnitalStarAlgHom.comp
      (P.ρ.comp (productGroupAlgebraIso G L).symm.toNonUnitalStarAlgHom)
  let Q : MaximalCStarTensorProduct (A := GroupAlgebra G) (B := GroupAlgebra L) →⋆ₙₐ[ℂ]
      (π.H →L[ℂ] π.H) :=
    (groupIntegratedRepresentation G π).ρ.comp (productTensorTrivialSlice G L)
  have hFQ : F = Q := by
    apply NonUnitalTensorModel.hom_ext
    intro x y
    change U.conjStarAlgEquiv (P.ρ (productTensorElement G L x y)) =
      (groupIntegratedRepresentation G π).ρ
        (productTensorTrivialSlice G L (maximalCStarTensorProductElementary x y))
    exact (productTrivialSlice_conjugate_tensor G L π x y).trans
      (congrArg (groupIntegratedRepresentation G π).ρ (productTensorTrivialSlice_spec G L x y)).symm
  have h := DFunLike.congr_fun hFQ ((productGroupAlgebraIso G L) a)
  change U.conjStarAlgEquiv (P.ρ ((productGroupAlgebraIso G L).symm
    ((productGroupAlgebraIso G L) a))) = (groupIntegratedRepresentation G π).ρ
      (productTensorTrivialSlice G L ((productGroupAlgebraIso G L) a)) at h
  change U.conjStarAlgEquiv (P.ρ a) = (groupIntegratedRepresentation G π).ρ
    (productTensorTrivialSlice G L ((productGroupAlgebraIso G L) a))
  exact (congrArg (fun b : GroupAlgebra (G × L) ↦ U.conjStarAlgEquiv (P.ρ b))
    ((productGroupAlgebraIso G L).symm_apply_apply a)).symm.trans h


/-- [Conjugating a continuous complex-linear operator by a surjective linear isometry
between complex Hilbert spaces preserves the finite rank of its range](goal). -/
lemma product_finrank_range_conjugate {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (U : E ≃ₗᵢ[ℂ] F) (T : E →L[ℂ] E) :
    Module.finrank ℂ (LinearMap.range (U.conjStarAlgEquiv T).toLinearMap) =
      Module.finrank ℂ (LinearMap.range T.toLinearMap) := by
  have hrange : LinearMap.range (U.conjStarAlgEquiv T).toLinearMap =
      (LinearMap.range T.toLinearMap).map U.toLinearEquiv.toLinearMap := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨T (U.symm x), ⟨U.symm x, rfl⟩, rfl⟩
    · rintro ⟨x, ⟨y, rfl⟩, rfl⟩
      refine ⟨U y, ?_⟩
      simp
  rw [hrange, U.toLinearEquiv.finrank_map_eq]

/-- For a unitary representation of the first group on a finite-dimensional Hilbert space,
[the closed-range dimension of any product group-algebra element in the integrated tensor
representation with the trivial second factor equals the closed-range dimension of its
trivial slice in the first integrated representation](goal). -/
lemma productClosedRangeDimension_trivialSlice (π : GroupUnitaryRepresentation G)
    [FiniteDimensional ℂ π.H] (a : GroupAlgebra (G × L)) :
    (groupIntegratedRepresentation (G × L)
      (tensorGroupRepresentation G L π (productTrivialRepresentation L))).closedRangeDimension a =
      (groupIntegratedRepresentation G π).closedRangeDimension (productTrivialSlice G L a) := by
  let : FiniteDimensional ℂ (groupIntegratedRepresentation (G × L)
      (tensorGroupRepresentation G L π (productTrivialRepresentation L))).H := by
    change FiniteDimensional ℂ
      (UniformSpace.Completion (π.H ⊗[ℂ] ProductTrivialHilbert.{u}))
    exact (tensorTrivialHilbertEquiv π.H).symm.finiteDimensional
  let : FiniteDimensional ℂ (groupIntegratedRepresentation G π).H := by
    change FiniteDimensional ℂ π.H
    infer_instance
  rw [productClosedRangeDimension_finrank, productClosedRangeDimension_finrank]
  have h := congrArg (fun T : π.H →L[ℂ] π.H ↦ Module.finrank ℂ (LinearMap.range T.toLinearMap))
    (productTrivialSlice_conjugate G L π a)
  have hconj := product_finrank_range_conjugate (tensorTrivialHilbertEquiv π.H)
    (show TensorHilbert G L π (productTrivialRepresentation L) →L[ℂ]
      TensorHilbert G L π (productTrivialRepresentation L) from
      (groupIntegratedRepresentation (G × L)
        (tensorGroupRepresentation G L π (productTrivialRepresentation L))).ρ a)
  exact congrArg Nat.cast (hconj.symm.trans h)

/-- If [an element of the product group algebra is positive](hyp:ha), then
[its trivial slice is positive in the first group algebra](goal). -/
lemma productTrivialSlice_positive {a : GroupAlgebra (G × L)}
    (ha : IsPositive (GroupAlgebra (G × L)) a) :
    IsPositive (GroupAlgebra G) (productTrivialSlice G L a) := by
  obtain ⟨b, rfl⟩ := ha
  exact ⟨productTrivialSlice G L b, by rw [map_mul, map_star]⟩

/-- For [a locally compact Hausdorff group L](hyp:L), the [trivial algebra-dual point](goal)
is the class of the integrated trivial representation in the dual of its full group
C-star algebra. -/
noncomputable def productTrivialAlgebraDualPoint : AlgebraDual.{u, u} (GroupAlgebra L) :=
  productFactorAlgebraDualEquiv L (Quotient.mk _ (productTrivialIrreducible L))

/-- For [locally compact Hausdorff groups G](hyp:G) and [L](hyp:L) with [one factor Moore, or
second countable and type I](hyp:h), the [trivial-factor dual inclusion](goal) sends [a point of
the first group-algebra dual](hyp:x) to the product algebra-dual point corresponding to it and the
trivial representation class of the second factor. -/
noncomputable def productTrivialDualInclusion
    (h : IsMooreOrCountableTypeI G ∨ IsMooreOrCountableTypeI L)
    (x : AlgebraDual.{u, u} (GroupAlgebra G)) : AlgebraDual.{u, u} (GroupAlgebra (G × L)) :=
  (productAlgebraDualHomeomorphism G L h).symm (x, productTrivialAlgebraDualPoint L)

/-- If [one factor group is Moore, or second countable and type I](hyp:h), then [the inclusion of
the first group-algebra dual into the product group-algebra dual using the trivial second factor
is continuous](goal). -/
lemma productTrivialDualInclusion_continuous
    (h : IsMooreOrCountableTypeI G ∨ IsMooreOrCountableTypeI L) :
    Continuous (productTrivialDualInclusion G L h) := by
  unfold productTrivialDualInclusion
  fun_prop

/-- Assume [one factor group is Moore, or second countable and type I](hyp:h), [every irreducible
representation of the first group is finite-dimensional](hyp:hG), and the full group C-star
algebras of [the first group](hyp:hA) and [the product group](hyp:hC) are separable and type I.
For [a positive element of the product group algebra](hyp:ha), [the weight of its trivial slice at
any point of the first algebra dual equals its original weight at the point obtained by adjoining
the trivial second factor](goal). -/
lemma productTrivialSlice_weight (h : IsMooreOrCountableTypeI G ∨ IsMooreOrCountableTypeI L)
    (hG : IsMooreGroup G)
    (hA : Assumptions.pin_26 (GroupAlgebra G))
    (hC : Assumptions.pin_26 (GroupAlgebra (G × L)))
    (a : GroupAlgebra (G × L)) (ha : IsPositive (GroupAlgebra (G × L)) a)
    (x : AlgebraDual.{u, u} (GroupAlgebra G)) :
    positiveElementWeight (GroupAlgebra G) hA (productTrivialSlice G L a)
      (productTrivialSlice_positive G L ha) x =
      positiveElementWeight (GroupAlgebra (G × L)) hC a ha
        (productTrivialDualInclusion G L h x) := by
  let e := productAlgebraDualHomeomorphism G L h
  let y := (productFactorAlgebraDualEquiv G).symm x
  let π : GroupIrreducibleRepresentation G := Quotient.out y
  let : FiniteDimensional ℂ π.1.H := hG π
  obtain ⟨hR, hRI, hπI, hσI, hext⟩ :=
    productAlgebraDual_tensor_class G L h π (productTrivialIrreducible L)
  have hπclass : Quotient.mk _ ⟨groupIntegratedRepresentation G π.1, hπI⟩ = x := by
    obtain ⟨_, hπ⟩ := productFactorAlgebraDualEquiv_spec G π
    refine hπ.symm.trans ?_
    change productFactorAlgebraDualEquiv G (Quotient.mk _ (Quotient.out y)) = _
    rw [Quotient.out_eq]
    exact (productFactorAlgebraDualEquiv G).apply_symm_apply _
  have hσclass : Quotient.mk _ ⟨groupIntegratedRepresentation L
      (productTrivialRepresentation L), hσI⟩ = productTrivialAlgebraDualPoint L := by
    obtain ⟨_, hσ⟩ := productFactorAlgebraDualEquiv_spec L (productTrivialIrreducible L)
    exact hσ.symm
  have hz : productTrivialDualInclusion G L h x = Quotient.mk _
      ⟨groupIntegratedRepresentation (G × L)
        (tensorGroupRepresentation G L π.1 (productTrivialRepresentation L)), hRI⟩ := by
    apply e.injective
    have hp : (Quotient.mk _ ⟨groupIntegratedRepresentation G π.1, hπI⟩,
        Quotient.mk _ ⟨groupIntegratedRepresentation L
          (productTrivialIrreducible L).1, hσI⟩) = (x, productTrivialAlgebraDualPoint L) :=
      Prod.ext hπclass hσclass
    exact (e.apply_symm_apply _).trans (hext.trans hp).symm
  conv_lhs => rw [← hπclass]
  rw [hz]
  exact (positiveElementWeight_eq (GroupAlgebra G) hA (productTrivialSlice G L a)
    (productTrivialSlice_positive G L ha) ⟨groupIntegratedRepresentation G π.1, hπI⟩).trans
    ((productClosedRangeDimension_trivialSlice G L π.1 a).symm.trans
      (positiveElementWeight_eq (GroupAlgebra (G × L)) hC a ha
        ⟨groupIntegratedRepresentation (G × L)
          (tensorGroupRepresentation G L π.1 (productTrivialRepresentation L)), hRI⟩).symm)

end Papers.PedersenFellMooreRanks
