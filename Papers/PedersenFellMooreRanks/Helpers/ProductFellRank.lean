module
public import Papers.PedersenFellMooreRanks.Helpers.ProductsData
public import Papers.PedersenFellMooreRanks.Helpers.WeightedPullbacks
public import Papers.PedersenFellMooreRanks.Helpers.TensorOperatorRanks
public import Papers.PedersenFellMooreRanks.Helpers.MaximalTensorSlice
public import Papers.PedersenFellMooreRanks.Helpers.ProductTrivial
public import Papers.PedersenFellMooreRanks.Helpers.ProductRankNaturality
public import Papers.PedersenFellMooreRanks.Helpers.ProductSectionRanks

/-!
# Fell ranks of products
-/

public section

universe u

namespace Papers.PedersenFellMooreRanks

open scoped TensorProduct


-- @env: S3
variable (G L : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  [LocallyCompactSpace L] [T2Space L]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [IsTopologicalGroup L] [LocallyCompactSpace L] [T2Space L] in
private lemma finiteDimensional_tensorHilbert
    {π : GroupUnitaryRepresentation G} {σ : GroupUnitaryRepresentation L}
    (hπ : FiniteDimensional ℂ π.H) (hσ : FiniteDimensional ℂ σ.H) :
    FiniteDimensional ℂ (TensorHilbert G L π σ) := by
  let : FiniteDimensional ℂ π.H := hπ
  let : FiniteDimensional ℂ σ.H := hσ
  let : FiniteDimensional ℂ (π.H ⊗[ℂ] σ.H) := inferInstance
  let : CompleteSpace (π.H ⊗[ℂ] σ.H) :=
    FiniteDimensional.complete ℂ (π.H ⊗[ℂ] σ.H)
  let e : UniformSpace.Completion (π.H ⊗[ℂ] σ.H) ≃ᵤ (π.H ⊗[ℂ] σ.H) :=
    UniformSpace.Completion.UniformCompletion.completeEquivSelf
  have he (x : π.H ⊗[ℂ] σ.H) :
      e (x : UniformSpace.Completion (π.H ⊗[ℂ] σ.H)) = x := by
    change (UniformSpace.Completion.cPkg).compare AbstractCompletion.ofComplete
      ((UniformSpace.Completion.cPkg).coe x) = _
    rw [AbstractCompletion.compare_coe]
    rfl
  let f : (π.H ⊗[ℂ] σ.H) →ₗ[ℂ] TensorHilbert G L π σ :=
    (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ)).toLinearMap
  have hsurj : Function.Surjective f := by
    intro x
    refine ⟨e x, ?_⟩
    apply e.injective
    simpa [f, UniformSpace.Completion.coe_toComplₗᵢ] using he (e x)
  exact FiniteDimensional.of_surjective f hsurj
/-- If [both groups are second countable and all their irreducible unitary representations
are finite-dimensional](hyp:hGL), then [every irreducible unitary representation of their
direct product is finite-dimensional](goal). -/
lemma productMoore_of_groupHypotheses (hGL : Assumptions.product_f_groups G L) :
    IsMooreGroup (G × L) := by
  have : SecondCountableTopology G := hGL.1.1
  have : SecondCountableTopology L := hGL.2.1
  let hfactor : IsMooreOrCountableTypeI G ∨ IsMooreOrCountableTypeI L :=
    Or.inl (Or.inl hGL.1.2)
  let e := productDualHomeomorphism G L hfactor
  intro ρ
  let t : UnitaryDual (G × L) := Quotient.mk _ ρ
  let p := e t
  let π : GroupIrreducibleRepresentation G := Quotient.out p.1
  let σ : GroupIrreducibleRepresentation L := Quotient.out p.2
  obtain ⟨hR, hMap⟩ :=
    Classical.choose_spec (choi_productDual_exists G L hfactor) π σ
  have hclasses :
      Quotient.mk _ ⟨tensorGroupRepresentation G L π.1 σ.1, hR⟩ = t := by
    apply e.injective
    calc
      e (Quotient.mk _ ⟨tensorGroupRepresentation G L π.1 σ.1, hR⟩) =
          (Quotient.mk _ π, Quotient.mk _ σ) := hMap
      _ = p := by
        dsimp [π, σ]
        exact Prod.ext (Quotient.out_eq p.1) (Quotient.out_eq p.2)
      _ = e t := rfl
  have hRel :
      GroupRepresentationUnitaryEquivalent (G × L)
        (tensorGroupRepresentation G L π.1 σ.1) ρ.1 := by
    exact Quotient.exact hclasses
  obtain ⟨U, _hU⟩ := hRel
  let : FiniteDimensional ℂ (tensorGroupRepresentation G L π.1 σ.1).H :=
    finiteDimensional_tensorHilbert G L (hGL.1.2 π) (hGL.2.2 σ)
  exact U.finiteDimensional

-- @node: lem:product-f
/-- If [both groups are second countable and all their irreducible unitary representations
are finite-dimensional](hyp:hGL), then [the Fell rank of the first group is at most that of
the direct product, and these ranks are equal whenever the second group has Fell rank
one](goal). -/
lemma fellRank_product (hGL : Assumptions.product_f_groups G L) :
    let hA := groupPin26_of_moore G hGL.1.1 hGL.1.2
    let hB := groupPin26_of_moore L hGL.2.1 hGL.2.2
    let hAB := by
      have : SecondCountableTopology G := hGL.1.1
      have : SecondCountableTopology L := hGL.2.1
      exact groupPin26_of_moore (G × L) inferInstance
        (productMoore_of_groupHypotheses G L hGL)
    groupFellRank G hA ≤ groupFellRank (G × L) hAB ∧
      (Assumptions.product_f_rank_one L hB → groupFellRank (G × L) hAB = groupFellRank G hA) := by
  have hpin26G : Assumptions.pin_26 (GroupAlgebra G) :=
    ⟨groupAlgebra_separable G hGL.1.1, mooreGroup_typeI G hGL.1.2⟩
  have hpin26L : Assumptions.pin_26 (GroupAlgebra L) :=
    ⟨groupAlgebra_separable L hGL.2.1, mooreGroup_typeI L hGL.2.2⟩
  have : SecondCountableTopology G := hGL.1.1
  have : SecondCountableTopology L := hGL.2.1
  have hMooreProduct : IsMooreGroup (G × L) :=
    productMoore_of_groupHypotheses G L hGL
  have hpin26Product : Assumptions.pin_26 (GroupAlgebra (G × L)) :=
    ⟨groupAlgebra_separable (G × L) inferInstance,
      mooreGroup_typeI (G × L) hMooreProduct⟩
  let hfactor : IsMooreOrCountableTypeI G ∨ IsMooreOrCountableTypeI L := Or.inl (Or.inl hGL.1.2)
  change algebraFellRank (GroupAlgebra G) hpin26G ≤
      algebraFellRank (GroupAlgebra (G × L)) hpin26Product ∧
    (algebraFellRank (GroupAlgebra L) hpin26L = 1 →
      algebraFellRank (GroupAlgebra (G × L)) hpin26Product =
        algebraFellRank (GroupAlgebra G) hpin26G)
  have hlower : algebraFellRank (GroupAlgebra G) hpin26G ≤
      algebraFellRank (GroupAlgebra (G × L)) hpin26Product := by
    apply product_globalFellRank_le
    intro x
    exact (product_pointFellRank_pullback_le hpin26G hpin26Product
      (productTrivialSlice G L) (productTrivialDualInclusion G L hfactor)
      (productTrivialDualInclusion_continuous G L hfactor)
      (productTrivialSlice_weight G L hfactor hGL.1.2 hpin26G hpin26Product) x).trans
        (product_pointFellRank_le_global (GroupAlgebra (G × L)) hpin26Product _)
  refine ⟨hlower, ?_⟩
  intro hLone
  apply le_antisymm ?_ hlower
  apply product_globalFellRank_le
  intro z
  exact (product_pointFellRank_tensor_le hpin26G hpin26L hpin26Product
    (productAlgebraDualHomeomorphism G L hfactor) (productTensorElement G L)
    (fun a b ha hb ↦ productTensorElement_positive G L ha hb)
    (productAlgebraTensor_weight G L hfactor hGL.1.2 hGL.2.2
      hpin26G hpin26L hpin26Product) (le_of_eq hLone) z).trans
        (product_pointFellRank_le_global (GroupAlgebra G) hpin26G _)


end Papers.PedersenFellMooreRanks
