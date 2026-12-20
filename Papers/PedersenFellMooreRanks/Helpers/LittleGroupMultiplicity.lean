module
public import Papers.PedersenFellMooreRanks.Helpers.LittleGroupHom
public import Papers.PedersenFellMooreRanks.Helpers.FiniteUnitaryRepresentations

/-!
# Little-group multiplicity

Finite-group irreducibility gives finite-dimensional inducing carriers. All algebraic
intertwiners are therefore continuous, and the unitary adjoint reverses their Hom orientation.
Together with the proved finite-coset intertwiner equivalence, this gives the paper's formula.
-/
@[expose] public section
namespace Papers.PedersenFellMooreRanks
open Set
universe u
variable (B F : Type u) [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B]
  [LocallyCompactSpace B] [T2Space B] [SecondCountableTopology B]
  [Group F] [TopologicalSpace F] [DiscreteTopology F] [Finite F]
  (φ : ContinuousFiniteAction B F) (x : SemidirectCharacters B F φ) (H : Subgroup F)
  (σ : GroupUnitaryRepresentation H)


/-- When the representation space of σ is finite-dimensional,
[the space of H-covariant functions on the finite group F is finite-dimensional over
the complex numbers](goal). -/
lemma inducedCovariantSpace_finiteDimensional [FiniteDimensional ℂ σ.H] :
    FiniteDimensional ℂ (inducedCovariantSpace F H σ) := by
  classical
  let : Fintype F := Fintype.ofFinite F
  let f : inducedCovariantSpace F H σ →ₗ[ℂ] (F → σ.H) := {
    toFun ξ := fun a ↦ ξ.1 a
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  apply FiniteDimensional.of_injective f
  intro ξ η hξη
  apply Subtype.ext
  apply lp.ext
  exact hξη

/-- If [H fixes x and σ is irreducible](hyp:hobjects), then for every irreducible
representation ρ of the stabilizer of x, [the multiplicity of the induction of ρ in
the induction of σ equals the multiplicity of σ in the restriction of ρ to H](goal). -/
theorem littleGroupMultiplicity
    (hobjects : Assumptions.decomposition_objects B F φ x H σ)
    (ρ : GroupIrreducibleRepresentation (semidirectStabilizer B F φ x)) :
    unitaryMultiplicity
      (littleGroupInduction B F φ x (semidirectStabilizer B F φ x) ρ.1 le_rfl)
      (littleGroupInduction B F φ x H σ hobjects.1) =
    unitaryMultiplicity σ
      (restrictUnitary ρ.1 (Subgroup.inclusion hobjects.1)
        (continuous_subtype_val.subtype_mk _)) := by
  classical
  let K := semidirectStabilizer B F φ x
  let hH : H ≤ K := hobjects.1
  let : FiniteDimensional ℂ σ.H := finiteGroupUnitary_finiteDimensional σ hobjects.2
  let : FiniteDimensional ℂ ρ.1.H := finiteGroupUnitary_finiteDimensional ρ.1 ρ.2
  let πσ := littleGroupInduction B F φ x H σ hH
  let πρ := littleGroupInduction B F φ x K ρ.1 le_rfl
  let ρH : GroupUnitaryRepresentation H := restrictUnitary ρ.1 (Subgroup.inclusion hH)
    (continuous_subtype_val.subtype_mk _)
  let : FiniteDimensional ℂ πσ.H := inducedCovariantSpace_finiteDimensional F H σ
  let : FiniteDimensional ℂ πρ.H := inducedCovariantSpace_finiteDimensional F K ρ.1
  let e : intertwinerSpace πσ πρ ≃ₗ[ℂ] intertwinerSpace σ ρH :=
    (intertwinerSpaceAlgebraicEquiv πσ πρ).trans
      ((littleGroupUnitaryAlgebraicHomEquiv B F φ x H σ hH ρ.1).trans
        (intertwinerSpaceAlgebraicEquiv σ ρH).symm)
  change unitaryMultiplicity πρ πσ = unitaryMultiplicity σ ρH
  exact (unitaryMultiplicity_symm πρ πσ).trans (linearDimension_congr e)

end Papers.PedersenFellMooreRanks

