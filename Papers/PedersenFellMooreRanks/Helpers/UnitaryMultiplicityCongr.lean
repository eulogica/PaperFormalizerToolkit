module
public import Papers.PedersenFellMooreRanks.Helpers.UnitaryIntertwiners

/-! # Unitary invariance of intertwiner multiplicity

Paper-owned checked proof helpers. No literature axiom is introduced.
-/

@[expose] public section

namespace Papers.PedersenFellMooreRanks
universe u
variable {G : Type u} [Group G] [TopologicalSpace G]
/-- For [a topological group](hyp:G), [two unitary representations](hyp:π,σ), and
[a complex-linear isometric bijection between their Hilbert spaces](hyp:U)
[that commutes with the group actions](hyp:hU), forgetting the metric gives
[an equivalence of the underlying algebraic representations](goal). -/
noncomputable def unitaryEquivalence_algebraicEquiv
    (π σ : GroupUnitaryRepresentation G)
    (U : π.H ≃ₗᵢ[ℂ] σ.H)
    (hU : ∀ g ξ, U (π.op g ξ) = σ.op g (U ξ)) :
    (unitaryToCont π).toRepresentation.Equiv (unitaryToCont σ).toRepresentation :=
  Representation.Equiv.mk U.toLinearEquiv (fun g ↦ by
    apply LinearMap.ext
    intro ξ
    exact hU g ξ)

/-- If [the two source representations are unitarily equivalent](hyp:hπ) and
[the two target representations are unitarily equivalent](hyp:hσ), and the source
spaces are finite-dimensional, [the corresponding intertwiner multiplicities agree](goal). -/
lemma unitaryMultiplicity_congr_unitary
    (π π' σ σ' : GroupUnitaryRepresentation G)
    [FiniteDimensional ℂ π.H] [FiniteDimensional ℂ π'.H]
    (hπ : GroupRepresentationUnitaryEquivalent G π π')
    (hσ : GroupRepresentationUnitaryEquivalent G σ σ') :
    unitaryMultiplicity π σ = unitaryMultiplicity π' σ' := by
  obtain ⟨U, hU⟩ := hπ
  obtain ⟨V, hV⟩ := hσ
  let e := representationHomCongr
    (unitaryEquivalence_algebraicEquiv π π' U hU)
    (unitaryEquivalence_algebraicEquiv σ σ' V hV)
  exact linearDimension_congr
    ((intertwinerSpaceAlgebraicEquiv π σ).trans
      (e.trans (intertwinerSpaceAlgebraicEquiv π' σ').symm))
end Papers.PedersenFellMooreRanks


