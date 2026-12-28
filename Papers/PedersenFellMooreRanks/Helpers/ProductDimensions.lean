module
public import Papers.PedersenFellMooreRanks.Helpers.ProductsData
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Dimension weights of product representations
-/

@[expose] public section

universe u
namespace Papers.PedersenFellMooreRanks
open scoped TensorProduct
variable (G L : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  [LocallyCompactSpace L] [T2Space L]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [IsTopologicalGroup L] [LocallyCompactSpace L] [T2Space L] in
/-- For two unitary representations on finite-dimensional complex Hilbert spaces,
[the dimension of their completed Hilbert tensor product equals the product of their
dimensions](goal). -/
lemma tensorHilbert_finrank (π : GroupUnitaryRepresentation G)
    (σ : GroupUnitaryRepresentation L) [FiniteDimensional ℂ π.H] [FiniteDimensional ℂ σ.H] :
    Module.finrank ℂ (TensorHilbert G L π σ) =
      Module.finrank ℂ π.H * Module.finrank ℂ σ.H := by
  let : CompleteSpace (π.H ⊗[ℂ] σ.H) := FiniteDimensional.complete ℂ (π.H ⊗[ℂ] σ.H)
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
  have hinj : Function.Injective f :=
    (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ)).injective
  let E := LinearEquiv.ofBijective f ⟨hinj, hsurj⟩
  calc
    Module.finrank ℂ (TensorHilbert G L π σ) = Module.finrank ℂ (π.H ⊗[ℂ] σ.H) :=
      E.finrank_eq.symm
    _ = Module.finrank ℂ π.H * Module.finrank ℂ σ.H := Module.finrank_tensorProduct

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] in
private lemma product_groupNaturalWeight_mk (π : GroupIrreducibleRepresentation G)
    [FiniteDimensional ℂ π.1.H] :
    groupNaturalWeight G (Quotient.mk _ π) = Module.finrank ℂ π.1.H := by
  let q : UnitaryDual G := Quotient.mk _ π
  have hrel : GroupRepresentationUnitaryEquivalent G (Quotient.out q).1 π.1 :=
    Quotient.exact (Quotient.out_eq q)
  obtain ⟨U, _⟩ := hrel
  change (HilbertRepresentation.hilbertDimension (Quotient.out q).1.H).toNat = _
  rw [hilbertDimension_eq_of_linearEquiv U.toLinearEquiv]
  rw [HilbertRepresentation.hilbertDimension, if_pos (inferInstance : FiniteDimensional ℂ π.1.H)]
  simp

/-- If [every irreducible representation of the first group is finite-dimensional](hyp:hG)
and [the same holds for the second group](hyp:hL), then [the natural dimension weight of
the representation class corresponding to a pair under the product-dual identification
equals the product of the two dimension weights](goal). -/
lemma productNaturalWeight (hG : IsMooreGroup G) (hL : IsMooreGroup L)
    (x : UnitaryDual G) (y : UnitaryDual L) :
    groupNaturalWeight (G × L)
      ((productDualHomeomorphism G L (Or.inl (Or.inl hG))).symm (x,y)) =
      groupNaturalWeight G x * groupNaturalWeight L y := by
  let hfactor : IsMooreOrCountableTypeI G ∨ IsMooreOrCountableTypeI L := Or.inl (Or.inl hG)
  let e := productDualHomeomorphism G L hfactor
  let π : GroupIrreducibleRepresentation G := Quotient.out x
  let σ : GroupIrreducibleRepresentation L := Quotient.out y
  let : FiniteDimensional ℂ π.1.H := hG π
  let : FiniteDimensional ℂ σ.1.H := hL σ
  obtain ⟨hR, hMap⟩ := Classical.choose_spec (choi_productDual_exists G L hfactor) π σ
  let τ : GroupIrreducibleRepresentation (G × L) :=
    ⟨tensorGroupRepresentation G L π.1 σ.1, hR⟩
  change e (Quotient.mk _ τ) = (Quotient.mk _ π, Quotient.mk _ σ) at hMap
  have ht : e.symm (x,y) = Quotient.mk _ τ := by
    apply e.injective
    rw [e.apply_symm_apply]
    simpa [π, σ, Quotient.out_eq] using hMap.symm
  have hfinite : FiniteDimensional ℂ τ.1.H := by
    change FiniteDimensional ℂ (TensorHilbert G L π.1 σ.1)
    let E := LinearEquiv.ofBijective
      (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := π.1.H ⊗[ℂ] σ.1.H)).toLinearMap
      ⟨(UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ)).injective, by
        let : CompleteSpace (π.1.H ⊗[ℂ] σ.1.H) :=
          FiniteDimensional.complete ℂ (π.1.H ⊗[ℂ] σ.1.H)
        intro z
        let E : UniformSpace.Completion (π.1.H ⊗[ℂ] σ.1.H) ≃ᵤ (π.1.H ⊗[ℂ] σ.1.H) :=
          UniformSpace.Completion.UniformCompletion.completeEquivSelf
        refine ⟨E z, ?_⟩
        apply E.injective
        change E ((E z : π.1.H ⊗[ℂ] σ.1.H) : UniformSpace.Completion _) = E z
        change (UniformSpace.Completion.cPkg).compare AbstractCompletion.ofComplete
          ((UniformSpace.Completion.cPkg).coe (E z)) = E z
        rw [AbstractCompletion.compare_coe]
        rfl⟩
    exact E.finiteDimensional
  let : FiniteDimensional ℂ τ.1.H := hfinite
  change groupNaturalWeight (G × L) (e.symm (x,y)) = _
  rw [ht, product_groupNaturalWeight_mk]
  change Module.finrank ℂ (TensorHilbert G L π.1 σ.1) = _
  rw [tensorHilbert_finrank G L π.1 σ.1]
  have hx : groupNaturalWeight G x = Module.finrank ℂ π.1.H := by
    rw [← Quotient.out_eq x]
    exact product_groupNaturalWeight_mk G (Quotient.out x)
  have hy : groupNaturalWeight L y = Module.finrank ℂ σ.1.H := by
    rw [← Quotient.out_eq y]
    exact product_groupNaturalWeight_mk L (Quotient.out y)
  rw [hx, hy]

end Papers.PedersenFellMooreRanks
