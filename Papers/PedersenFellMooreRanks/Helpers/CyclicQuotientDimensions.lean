module

public import Papers.PedersenFellMooreRanks.Helpers.LittleGroupExhaustion
public import Papers.PedersenFellMooreRanks.Helpers.LittleGroupDimensions
public import Papers.PedersenFellMooreRanks.Helpers.ElementaryGammaRanks

/-!
# Divisor dimensions for a finite cyclic quotient

Little-group exhaustion and the actual covariant-carrier dimension formula express each
irreducible dimension as a stabilizer index times an irreducible stabilizer dimension.
A subgroup of the cyclic quotient is cyclic and has one-dimensional irreducibles. Its index
divides the quotient order. The finite-dimensional version uses only local proofs; the generic
wrapper obtains finite dimension from the Moore source theorem. Gamma_k instead uses the proved
finite-group result, so its divisor assertion is independent of literature postulates.
-/

@[expose] public section

namespace Papers.PedersenFellMooreRanks
universe u
/-- [For a second countable, locally compact Hausdorff abelian group B and a finite
discrete cyclic group F acting continuously on B, the dimension of every finite-dimensional
irreducible unitary representation of their semidirect product divides the order of F](goal). -/
theorem cyclicFiniteSemidirect_irreducible_finrank_dvd_of_finiteDimensional
    (B F : Type u) [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B]
    [LocallyCompactSpace B] [T2Space B] [SecondCountableTopology B]
    [Group F] [TopologicalSpace F] [DiscreteTopology F] [Finite F] [IsCyclic F]
    (φ : ContinuousFiniteAction B F)
    (π : GroupIrreducibleRepresentation (SemidirectGroup B F φ))
    [FiniteDimensional ℂ π.1.H] :
    Module.finrank ℂ π.1.H ∣ Nat.card F := by
  obtain ⟨x, σ, U, hU⟩ := littleGroup_exhaustion_of_finiteDimensional B F φ π
  have : FiniteDimensional ℂ σ.1.H := finiteGroup_irreducible_finiteDimensional σ
  have hdσ : Module.finrank ℂ σ.1.H = 1 := abelian_irreducible_finrank_eq_one σ
  have hdπ : Module.finrank ℂ π.1.H = (semidirectStabilizer B F φ x).index := by
    calc
      Module.finrank ℂ π.1.H =
        Module.finrank ℂ (littleGroupInduction B F φ x
          (semidirectStabilizer B F φ x) σ.1 le_rfl).H := U.toLinearEquiv.finrank_eq.symm
      _ = (semidirectStabilizer B F φ x).index * Module.finrank ℂ σ.1.H :=
        inducedCovariantSpace_finrank F (semidirectStabilizer B F φ x) σ.1
      _ = (semidirectStabilizer B F φ x).index := by rw [hdσ, mul_one]
  rw [hdπ]
  exact (semidirectStabilizer B F φ x).index_dvd_card

-- keep: Preserve the verified public cyclicFiniteSemidirect_irreducible_finrank_dvd interface in CyclicQuotientDimensions from the existing proof snapshot. It currently has no caller in this run; keeping its exact statement and proof maintains the reusable compatibility API requested for this formalization.
/-- [For a second countable, locally compact Hausdorff abelian group B and a finite
discrete cyclic group F acting continuously on B, the complex dimension of every
irreducible unitary representation of their semidirect product divides the order of F](goal). -/
theorem cyclicFiniteSemidirect_irreducible_finrank_dvd
    (B F : Type u) [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B]
    [LocallyCompactSpace B] [T2Space B] [SecondCountableTopology B]
    [Group F] [TopologicalSpace F] [DiscreteTopology F] [Finite F] [IsCyclic F]
    (φ : ContinuousFiniteAction B F)
    (π : GroupIrreducibleRepresentation (SemidirectGroup B F φ)) :
    Module.finrank ℂ π.1.H ∣ Nat.card F := by
  have : FiniteDimensional ℂ π.1.H := semidirectGroup_moore B F φ π
  exact cyclicFiniteSemidirect_irreducible_finrank_dvd_of_finiteDimensional B F φ π

/-- For [k at least one](hyp:hk), [the complex dimension of every irreducible unitary
representation of the group Γₖ divides k](goal). -/
theorem gamma_irreducible_finrank_dvd (k : ℕ) (hk : 1 ≤ k)
    (π : GroupIrreducibleRepresentation (gammaGroup k hk)) :
    Module.finrank ℂ π.1.H ∣ k := by
  have : NeZero k := ⟨by omega⟩
  let B := Multiplicative (ZMod k → ZMod 2)
  let F := Multiplicative (ZMod k)
  let φ : ContinuousFiniteAction B F := ⟨gammaAction k, fun _ ↦ continuous_of_discreteTopology⟩
  let S := SemidirectGroup B F φ
  have : DiscreteTopology S :=
    DiscreteTopology.of_continuous_injective (β := B × F) continuous_induced_dom
      SemidirectProduct.equivProd.injective
  let σ : GroupUnitaryRepresentation S := {
    H := π.1.H
    op := π.1.op
    map_one := π.1.map_one
    map_mul := π.1.map_mul
    isUnitary := π.1.isUnitary
    stronglyContinuous := fun _ ↦ continuous_of_discreteTopology }
  have hi : σ.IsIrreducible := π.2
  have : FiniteDimensional ℂ σ.H := finiteGroup_irreducible_finiteDimensional π
  have hd := cyclicFiniteSemidirect_irreducible_finrank_dvd_of_finiteDimensional B F φ ⟨σ, hi⟩
  change Module.finrank ℂ π.1.H ∣ Nat.card (Multiplicative (ZMod k)) at hd
  simpa [Nat.card_eq_fintype_card, ZMod.card] using hd

end Papers.PedersenFellMooreRanks
