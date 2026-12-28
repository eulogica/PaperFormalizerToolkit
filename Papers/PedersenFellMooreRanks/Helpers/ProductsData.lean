module
public import Papers.PedersenFellMooreRanks.Helpers.ProductGroupAlgebraTensor

/-!
# The direct Choi group-product bridges

The generic maximal tensor product is constructed in `MaximalCStarTensorProduct.lean`. The
identification of the group C*-algebra of a product with the maximal tensor product is proved in
`ProductGroupAlgebraTensor.lean`. The description of the dual of a product remains a published
Choi input. Canonicality is recorded on exterior tensor representations; no group rank conclusion
is assumed here.
-/

@[expose] public section

universe u

namespace Papers.PedersenFellMooreRanks

-- @env: S3
variable (G L : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  [LocallyCompactSpace L] [T2Space L]

/-- For [a locally compact Hausdorff group G](hyp:G) and
[a locally compact Hausdorff group L](hyp:L), the [product group algebra identification](goal)
is a chosen complex star-algebra isomorphism from the full group algebra of their direct product
to the maximal tensor product of their full group algebras. -/
noncomputable def productGroupAlgebraIso :=
  Classical.choose (choi_productGroupAlgebra_exists G L)

/-- For unitary representations π and σ of G and L and elements a and b of their group algebras,
[integrating the tensor representation at the inverse image of the elementary tensor a ⊗ b
gives the completed tensor product of the operators obtained by integrating π at a and σ at b](goal).
-/
lemma productGroupAlgebraIso_tensor_spec
    (π : GroupUnitaryRepresentation G) (σ : GroupUnitaryRepresentation L)
    (a : GroupAlgebra G) (b : GroupAlgebra L) :
    (show TensorHilbert G L π σ →L[ℂ] TensorHilbert G L π σ from
      (groupIntegratedRepresentation (G × L) (tensorGroupRepresentation G L π σ)).ρ
        ((productGroupAlgebraIso G L).symm (maximalCStarTensorProductElementary a b))) =
      (TensorProduct.mapL
        (show π.H →L[ℂ] π.H from (groupIntegratedRepresentation G π).ρ a)
        (show σ.H →L[ℂ] σ.H from (groupIntegratedRepresentation L σ).ρ b)).completion :=
  Classical.choose_spec (choi_productGroupAlgebra_exists G L) π σ a b

/-- Choi (2023), §2.4 Remark 2.14 and Appendix A Proposition A.1 (equivalently Corollary A.5)
give the group-dual homeomorphism when either factor is Type I. The statement records its
action on exterior tensor products of irreducible representations. -/
axiom choi_productDual_exists (hTypeI : IsTypeIGroup G ∨ IsTypeIGroup L) :
    ∃ e : UnitaryDual (G × L) ≃ₜ (UnitaryDual G × UnitaryDual L),
      ∀ (π : GroupIrreducibleRepresentation G) (σ : GroupIrreducibleRepresentation L),
        ∃ hR : (tensorGroupRepresentation G L π.1 σ.1).IsIrreducible,
          e (Quotient.mk _ ⟨tensorGroupRepresentation G L π.1 σ.1, hR⟩) =
            (Quotient.mk _ π, Quotient.mk _ σ)
/-- For [a locally compact Hausdorff group G](hyp:G) and
[a locally compact Hausdorff group L](hyp:L), if [at least one factor is Type I](hyp:hTypeI),
the [product dual homeomorphism](goal) is a chosen homeomorphism from the unitary dual of their
direct product to the product of their unitary duals. -/
noncomputable def productDualHomeomorphism (hTypeI : IsTypeIGroup G ∨ IsTypeIGroup L) :=
  Classical.choose (choi_productDual_exists G L hTypeI)

-- @node: def:product-dual
/-- For [a locally compact Hausdorff group G](hyp:G) and
[a locally compact Hausdorff group L](hyp:L) with [at least one Type I factor](hyp:hTypeI),
the [product identification](goal) pairs the full group algebra isomorphism with the
homeomorphism between the product group's unitary dual and the product of the factor duals. -/
noncomputable def productDualIdentification (hTypeI : IsTypeIGroup G ∨ IsTypeIGroup L) :=
  (productGroupAlgebraIso G L, productDualHomeomorphism G L hTypeI)

end Papers.PedersenFellMooreRanks
