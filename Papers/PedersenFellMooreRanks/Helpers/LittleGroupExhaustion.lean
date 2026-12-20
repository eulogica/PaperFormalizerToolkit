module
public import Papers.PedersenFellMooreRanks.Helpers.UnitarySchur
public import Papers.PedersenFellMooreRanks.Helpers.LittleGroupToRepresentation
public import Papers.PedersenFellMooreRanks.Helpers.SemidirectWeightSpaces
public import Papers.PedersenFellMooreRanks.Helpers.CommonEigencharacters

/-! # Exhaustion by actual little-group induction

A character eigenvector gives a nonzero stabilizer weight space and an irreducible
constituent. Finite-index Frobenius constructs a nonzero map from its actual induced
model. Proven irreducibility and unitary Schur normalization identify the models.
Every irreducible has a continuous character eigenvector by the finite-dimensional
abelian invariant-line argument. Explicit finite-dimensional variants use only standard
foundations; the original general wrappers obtain that hypothesis from the existing Moore
finite-extension input.
-/
@[expose] public section
namespace Papers.PedersenFellMooreRanks
universe u
variable (B F : Type u) [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B]
  [LocallyCompactSpace B] [T2Space B] [SecondCountableTopology B]
  [Group F] [TopologicalSpace F] [DiscreteTopology F] [Finite F]
  (φ : ContinuousFiniteAction B F)

/-- If a finite-dimensional irreducible representation of the semidirect product
[has a nonzero vector on which the abelian subgroup acts by a specified character](hyp:hx),
then [it is unitarily equivalent to the representation induced from that character
and some irreducible representation of its stabilizer](goal). -/
lemma littleGroup_exhaustion_of_liesOver_of_finiteDimensional
    (π : GroupIrreducibleRepresentation (SemidirectGroup B F φ))
    [FiniteDimensional ℂ π.1.H]
    (x : SemidirectCharacters B F φ) (hx : liesOver B F φ π x) :
    ∃ ρ : GroupIrreducibleRepresentation (semidirectStabilizer B F φ x),
      GroupRepresentationUnitaryEquivalent (SemidirectGroup B F φ)
        (littleGroupInduction B F φ x (semidirectStabilizer B F φ x) ρ.1 le_rfl) π.1 := by
  obtain ⟨ρ, U, hU, hχ⟩ := semidirect_exists_weight_constituent_of_finiteDimensional B F φ π x hx
    (semidirectStabilizer B F φ x) le_rfl
  obtain ⟨T, hT, hTi⟩ := exists_nonzero_littleGroup_to_representation B F φ x
    (semidirectStabilizer B F φ x) le_rfl ρ π.1 U hU hχ
  let : FiniteDimensional ℂ ρ.1.H := finiteGroupUnitary_finiteDimensional ρ.1 ρ.2
  let : FiniteDimensional ℂ
      (littleGroupInduction B F φ x (semidirectStabilizer B F φ x) ρ.1 le_rfl).H :=
    inducedCovariantSpace_finiteDimensional F (semidirectStabilizer B F φ x) ρ.1
  exact ⟨ρ, groupUnitaryEquivalent_of_nonzero_intertwiner _ _
    (littleGroupInduction_irreducible B F φ x ρ) π.2 T hT hTi⟩

omit [IsTopologicalGroup B] [LocallyCompactSpace B] [T2Space B] [SecondCountableTopology B]
  [DiscreteTopology F] [Finite F] in
/-- [Every finite-dimensional irreducible representation of the semidirect product
has a nonzero vector on which the abelian subgroup acts by a continuous
circle-valued character](goal). -/
lemma semidirect_irreducible_liesOver_of_finiteDimensional
    (π : GroupIrreducibleRepresentation (SemidirectGroup B F φ))
    [FiniteDimensional ℂ π.1.H] :
    ∃ x : SemidirectCharacters B F φ, liesOver B F φ π x := by
  let : Nontrivial π.1.H := π.2.1
  let i : B →* SemidirectGroup B F φ := SemidirectProduct.inl
  have hcont : Continuous i := by
    rw [continuous_induced_rng (f := fun g : SemidirectGroup B F φ ↦ (g.left, g.right))]
    exact continuous_id.prodMk continuous_const
  let πB := restrictUnitary π.1 i hcont
  let : FiniteDimensional ℂ πB.H := show FiniteDimensional ℂ π.1.H from inferInstance
  let : Nontrivial πB.H := show Nontrivial π.1.H from inferInstance
  obtain ⟨x, ξ, hξ, hx⟩ := abelianUnitary_exists_eigencharacter πB
  exact ⟨x, ξ, hξ, hx⟩

/-- [Every finite-dimensional irreducible representation of the semidirect product
is unitarily equivalent to one induced from a continuous character of the abelian
subgroup and an irreducible representation of that character's stabilizer](goal). -/
lemma littleGroup_exhaustion_of_finiteDimensional
    (π : GroupIrreducibleRepresentation (SemidirectGroup B F φ))
    [FiniteDimensional ℂ π.1.H] :
    ∃ (x : SemidirectCharacters B F φ)
      (ρ : GroupIrreducibleRepresentation (semidirectStabilizer B F φ x)),
      GroupRepresentationUnitaryEquivalent (SemidirectGroup B F φ)
        (littleGroupInduction B F φ x (semidirectStabilizer B F φ x) ρ.1 le_rfl) π.1 := by
  obtain ⟨x, hx⟩ := semidirect_irreducible_liesOver_of_finiteDimensional B F φ π
  obtain ⟨ρ, hρ⟩ := littleGroup_exhaustion_of_liesOver_of_finiteDimensional B F φ π x hx
  exact ⟨x, ρ, hρ⟩

/-- If an irreducible representation of the semidirect product [has a nonzero
vector on which the abelian subgroup acts by a specified character](hyp:hx), then
[it is unitarily equivalent to the representation induced from that character
and some irreducible representation of its stabilizer](goal). -/
lemma littleGroup_exhaustion_of_liesOver
    (π : GroupIrreducibleRepresentation (SemidirectGroup B F φ))
    (x : SemidirectCharacters B F φ) (hx : liesOver B F φ π x) :
    ∃ ρ : GroupIrreducibleRepresentation (semidirectStabilizer B F φ x),
      GroupRepresentationUnitaryEquivalent (SemidirectGroup B F φ)
        (littleGroupInduction B F φ x (semidirectStabilizer B F φ x) ρ.1 le_rfl) π.1 := by
  let : FiniteDimensional ℂ π.1.H := semidirectGroup_moore B F φ π
  exact littleGroup_exhaustion_of_liesOver_of_finiteDimensional B F φ π x hx

/-- [Every irreducible representation of the semidirect product has a nonzero
vector on which the abelian subgroup acts by a continuous circle-valued character](goal). -/
lemma semidirect_irreducible_liesOver
    (π : GroupIrreducibleRepresentation (SemidirectGroup B F φ)) :
    ∃ x : SemidirectCharacters B F φ, liesOver B F φ π x := by
  let : FiniteDimensional ℂ π.1.H := semidirectGroup_moore B F φ π
  exact semidirect_irreducible_liesOver_of_finiteDimensional B F φ π

-- keep: Preserve the verified public littleGroup_exhaustion interface in LittleGroupExhaustion from the existing proof snapshot. It currently has no caller in this run; keeping its exact statement and proof maintains the reusable compatibility API requested for this formalization.
/-- [Every irreducible representation of the semidirect product is unitarily
equivalent to one induced from a continuous character of the abelian subgroup
and an irreducible representation of that character's stabilizer](goal). -/
lemma littleGroup_exhaustion
    (π : GroupIrreducibleRepresentation (SemidirectGroup B F φ)) :
    ∃ (x : SemidirectCharacters B F φ)
      (ρ : GroupIrreducibleRepresentation (semidirectStabilizer B F φ x)),
      GroupRepresentationUnitaryEquivalent (SemidirectGroup B F φ)
        (littleGroupInduction B F φ x (semidirectStabilizer B F φ x) ρ.1 le_rfl) π.1 := by
  let : FiniteDimensional ℂ π.1.H := semidirectGroup_moore B F φ π
  exact littleGroup_exhaustion_of_finiteDimensional B F φ π

end Papers.PedersenFellMooreRanks


