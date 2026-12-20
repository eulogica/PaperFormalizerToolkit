module
public import Papers.PedersenFellMooreRanks.Helpers.LittleGroupMultiplicity
public import Papers.PedersenFellMooreRanks.Helpers.LittleGroupToRepresentation
public import Papers.PedersenFellMooreRanks.Helpers.LittleGroupIrreducibility
public import Papers.PedersenFellMooreRanks.Helpers.UnitarySchur
public import Papers.PedersenFellMooreRanks.Helpers.UnitaryMultiplicityCongr
public import Papers.PedersenFellMooreRanks.Helpers.CircleCharacterRepresentation
public import Papers.PedersenFellMooreRanks.Helpers.FiniteUnitaryRepresentations
public import Papers.PedersenFellMooreRanks.Helpers.SemidirectInflation

/-! # FiniteUnitaryMultiplicityTools

Paper-owned proof helpers for the first-family Fell rank; no new literature axioms.
-/

@[expose] public section

universe u


namespace Papers.PedersenFellMooreRanks

open Set
variable (B F : Type u) [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B]
  [LocallyCompactSpace B] [T2Space B] [SecondCountableTopology B]
  [Group F] [TopologicalSpace F] [DiscreteTopology F] [Finite F]
  (φ : ContinuousFiniteAction B F)

-- @node: helper:semidirectStabilizer-one
/-- For a continuous action of a finite discrete group F on B,
[every element of F fixes the trivial character of B, so its stabilizer is all of F](goal). -/
lemma semidirectStabilizer_one :
    semidirectStabilizer B F φ (1 : PontryaginDual B) = ⊤ := by
  apply top_unique
  intro f _
  change dualAction B F φ f (1 : PontryaginDual B) = (1 : PontryaginDual B)
  apply PontryaginDual.ext
  intro b
  exact (Classical.choose_spec (dualAction_exists B F φ) f (1 : PontryaginDual B) b).trans
    (by simp)

-- @node: helper:trivialCharacterFullStabilizerRestriction
/-- For [a locally compact, second countable Hausdorff commutative topological group B](hyp:B),
[a finite discrete group F](hyp:F), [a continuous action of F on B](hyp:φ), and
[an irreducible unitary representation of F](hyp:ρ), the
[restriction to the stabilizer of the trivial character of B](goal) is an irreducible
unitary representation of that stabilizer, which is all of F. -/
noncomputable def trivialCharacterFullStabilizerRestriction
    (ρ : GroupIrreducibleRepresentation F) :
    GroupIrreducibleRepresentation (semidirectStabilizer B F φ (1 : PontryaginDual B)) := by
  refine ⟨restrictUnitary ρ.1 (semidirectStabilizer B F φ (1 : PontryaginDual B)).subtype
    continuous_subtype_val, ρ.2.1, ?_⟩
  intro W hclosed hW
  apply ρ.2.2 W hclosed
  intro f ξ hξ
  have hf : f ∈ semidirectStabilizer B F φ (1 : PontryaginDual B) := by
    rw [semidirectStabilizer_one]
    trivial
  exact hW ⟨f, hf⟩ ξ hξ

set_option backward.isDefEq.respectTransparency false in
-- @node: helper:fullStabilizerInduction-trivialCharacter-equivalent-inflation
/-- For an irreducible unitary representation of F, [little-group induction from its
restriction to the stabilizer of the trivial character of B is unitarily equivalent
to its inflation to the semidirect product of B by F](goal). -/
lemma fullStabilizerInduction_trivialCharacter_equivalent_inflation
    (ρ : GroupIrreducibleRepresentation F) :
    GroupRepresentationUnitaryEquivalent (SemidirectGroup B F φ)
      (littleGroupInduction B F φ (1 : PontryaginDual B)
        (semidirectStabilizer B F φ (1 : PontryaginDual B))
        (trivialCharacterFullStabilizerRestriction B F φ ρ).1 le_rfl)
      (semidirectInflateUnitary B F φ ρ.1) := by
  let σ := trivialCharacterFullStabilizerRestriction B F φ ρ
  let π := semidirectInflateIrreducible B F φ ρ
  let θ := littleGroupInduction B F φ (1 : PontryaginDual B)
    (semidirectStabilizer B F φ (1 : PontryaginDual B)) σ.1 le_rfl
  let U : σ.1.H →ₗᵢ[ℂ] π.1.H := LinearIsometry.id
  have hU : ∀ g ξ, U (σ.1.op g ξ) = π.1.op (SemidirectProduct.inr g.1) (U ξ) :=
    fun _ _ ↦ rfl
  have hχ : ∀ ξ b, π.1.op (SemidirectProduct.inl b) (U ξ) =
      ((1 : PontryaginDual B) b : ℂ) • U ξ := by
    intro ξ b
    change ρ.1.op 1 ξ = ((1 : PontryaginDual B) b : ℂ) • ξ
    rw [ρ.1.map_one]
    simp
  obtain ⟨T, hT, hTi⟩ := exists_nonzero_littleGroup_to_representation B F φ
    (1 : PontryaginDual B) _ le_rfl σ π.1 U hU hχ
  let : FiniteDimensional ℂ σ.1.H := finiteGroupUnitary_finiteDimensional σ.1 σ.2
  let : FiniteDimensional ℂ θ.H := inducedCovariantSpace_finiteDimensional F _ σ.1
  let : FiniteDimensional ℂ π.1.H := finiteGroupUnitary_finiteDimensional ρ.1 ρ.2
  exact groupUnitaryEquivalent_of_nonzero_intertwiner θ π.1
    (littleGroupInduction_irreducible B F φ _ σ) π.2 T hT hTi


-- @node: helper:subgroup-le-semidirectStabilizer-one
/-- [Every subgroup of F is contained in the stabilizer of the trivial character of B](goal)
under the dual action associated with the given continuous action of F on B. -/
lemma subgroup_le_semidirectStabilizer_one (H : Subgroup F) :
    H ≤ semidirectStabilizer B F φ (1 : PontryaginDual B) := by
  rw [semidirectStabilizer_one]
  exact le_top

set_option backward.isDefEq.respectTransparency false in
-- @node: helper:inflationInductionMultiplicity
/-- For irreducible unitary representations σ of a subgroup H of F and ρ of F,
[the multiplicity between the inflation of ρ and the little-group representation
induced from σ at the trivial character equals the multiplicity between σ and the
restriction of ρ to H](goal). -/
theorem inflationInductionMultiplicity (H : Subgroup F)
    (σ : GroupIrreducibleRepresentation H) (ρ : GroupIrreducibleRepresentation F) :
    unitaryMultiplicity (semidirectInflateUnitary B F φ ρ.1)
      (littleGroupInduction B F φ (1 : PontryaginDual B) H σ.1
        (subgroup_le_semidirectStabilizer_one B F φ H)) =
      unitaryMultiplicity σ.1 (restrictUnitary ρ.1 H.subtype continuous_subtype_val) := by
  let hH := subgroup_le_semidirectStabilizer_one B F φ H
  let ρK := trivialCharacterFullStabilizerRestriction B F φ ρ
  let θ := littleGroupInduction B F φ (1 : PontryaginDual B)
    (semidirectStabilizer B F φ (1 : PontryaginDual B)) ρK.1 le_rfl
  let π := semidirectInflateUnitary B F φ ρ.1
  let δ := littleGroupInduction B F φ (1 : PontryaginDual B) H σ.1 hH
  let : FiniteDimensional ℂ ρK.1.H := finiteGroupUnitary_finiteDimensional ρK.1 ρK.2
  let : FiniteDimensional ℂ θ.H := inducedCovariantSpace_finiteDimensional F _ ρK.1
  let : FiniteDimensional ℂ π.H := finiteGroupUnitary_finiteDimensional ρ.1 ρ.2
  have hEq := fullStabilizerInduction_trivialCharacter_equivalent_inflation B F φ ρ
  have hc := unitaryMultiplicity_congr_unitary θ π δ δ hEq
    (groupRepresentationUnitaryEquivalent_refl _ δ)
  have hm := littleGroupMultiplicity B F φ (1 : PontryaginDual B) H σ.1 ⟨hH, σ.2⟩ ρK
  exact hc.symm.trans hm


end Papers.PedersenFellMooreRanks

namespace Papers.PedersenFellMooreRanks
variable {G ι : Type} [Group G] [TopologicalSpace G] [Fintype ι]
set_option backward.isDefEq.respectTransparency false in
-- @node: helper:character-multiplicity-ge-of-independent-eigenvectors
/-- For a character χ and a finite-dimensional unitary representation ρ, if
[a finite family of vectors is linearly independent over the complex numbers](hyp:he)
and [every vector in the family transforms under each group element by multiplication
by its χ-value](hyp:heigen), then [the multiplicity of χ in ρ is at least the number
of vectors in the family](goal). -/
lemma character_multiplicity_ge_of_independent_eigenvectors
    (χ : PontryaginDual G) (ρ : GroupUnitaryRepresentation G)
    [FiniteDimensional ℂ ρ.H] (e : ι → ρ.H) (he : LinearIndependent ℂ e)
    (heigen : ∀ g i, ρ.op g (e i) = (χ g : ℂ) • e i) :
    (Fintype.card ι : ℕ∞) ≤ unitaryMultiplicity (circleCharacterUnitaryRepresentation χ) ρ := by
  classical
  let σ := circleCharacterUnitaryRepresentation χ
  let T (i : ι) : intertwinerSpace σ ρ := by
    let A : ℂ →L[ℂ] ρ.H := (1 : ℂ →L[ℂ] ℂ).smulRight (e i)
    refine ⟨A, ?_⟩
    apply (Classical.choose_spec (intertwinerSpace_exists σ ρ) A).mpr
    change ∀ (g : G) (z : ℂ), ((χ g : ℂ)*z) • e i = ρ.op g (z • e i)
    intro g z
    rw [map_smul, heigen, smul_smul, mul_comm]
  let ev : intertwinerSpace σ ρ →ₗ[ℂ] ρ.H := {
    toFun A := (show ℂ →L[ℂ] ρ.H from A.1) 1
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  have hT : LinearIndependent ℂ T := by
    apply LinearIndependent.of_comp ev
    have hte : ev ∘ T = e := by
      funext i
      change (1 : ℂ) • e i = e i
      exact one_smul ℂ _
    rw [hte]
    exact he
  let : FiniteDimensional ℂ σ.H := by change FiniteDimensional ℂ ℂ; infer_instance
  let : FiniteDimensional ℂ (intertwinerSpace σ ρ) := intertwinerSpace_finiteDimensional σ ρ
  have hcard := hT.fintype_card_le_finrank
  change (Fintype.card ι : ℕ∞) ≤ linearDimension (intertwinerSpace σ ρ)
  rw [linearDimension, if_pos (inferInstance : FiniteDimensional ℂ (intertwinerSpace σ ρ))]
  exact_mod_cast hcard

end Papers.PedersenFellMooreRanks

namespace Papers.PedersenFellMooreRanks
variable {G : Type u} [Group G] [TopologicalSpace G]
-- @node: helper:exists-nonzero-unitary-intertwiner-of-multiplicity-pos
/-- For finite-dimensional unitary representations π and σ, if
[their multiplicity is positive](hyp:hm), then [there is a nonzero continuous complex-linear
map from the space of π to the space of σ that commutes with every group action](goal). -/
lemma exists_nonzero_unitary_intertwiner_of_multiplicity_pos
    (π σ : GroupUnitaryRepresentation G)
    [FiniteDimensional ℂ π.H] [FiniteDimensional ℂ σ.H]
    (hm : 0 < unitaryMultiplicity π σ) :
    ∃ T : π.H →L[ℂ] σ.H, T ≠ 0 ∧ ∀ g ξ, T (π.op g ξ) = σ.op g (T ξ) := by
  let hfd := intertwinerSpace_finiteDimensional π σ
  let : FiniteDimensional ℂ (intertwinerSpace π σ) := hfd
  have hpos : 0 < Module.finrank ℂ (intertwinerSpace π σ) := by
    have hm' : (0 : ℕ∞) < (Module.finrank ℂ (intertwinerSpace π σ) : ℕ∞) := by
      simpa only [unitaryMultiplicity, linearDimension, if_pos hfd] using hm
    exact_mod_cast hm'
  let : Nontrivial (intertwinerSpace π σ) := Module.finrank_pos_iff.mp hpos
  obtain ⟨T, hT⟩ := exists_ne (0 : intertwinerSpace π σ)
  refine ⟨T.1, ?_, (Classical.choose_spec (intertwinerSpace_exists π σ) T.1).mp T.2⟩
  intro hz
  exact hT (Subtype.ext hz)

-- @node: helper:exists-nonzero-reverse-intertwiner-of-multiplicity-pos
/-- For finite-dimensional unitary representations π and σ, if
[their multiplicity is positive](hyp:hm), then [there is a nonzero continuous complex-linear
map from the space of σ to the space of π that commutes with every group action](goal). -/
lemma exists_nonzero_reverse_intertwiner_of_multiplicity_pos
    (π σ : GroupUnitaryRepresentation G)
    [FiniteDimensional ℂ π.H] [FiniteDimensional ℂ σ.H]
    (hm : 0 < unitaryMultiplicity π σ) :
    ∃ T : σ.H →L[ℂ] π.H, T ≠ 0 ∧ ∀ g ξ, T (σ.op g ξ) = π.op g (T ξ) := by
  apply exists_nonzero_unitary_intertwiner_of_multiplicity_pos σ π
  rw [unitaryMultiplicity_symm σ π]
  exact hm

-- @node: helper:unitaryMultiplicity-self-irreducible
/-- If [a finite-dimensional unitary representation π is irreducible](hyp:hπ),
then [its multiplicity with itself is one](goal). -/
lemma unitaryMultiplicity_self_irreducible (π : GroupUnitaryRepresentation G)
    [FiniteDimensional ℂ π.H] (hπ : π.IsIrreducible) : unitaryMultiplicity π π = 1 := by
  have hfd := intertwinerSpace_finiteDimensional π π
  simp only [unitaryMultiplicity, linearDimension, if_pos hfd,
    unitary_irreducible_finrank_end_eq_one π hπ, Nat.cast_one]

-- @node: helper:unitaryMultiplicity-eq-one-of-unitaryEquivalent
/-- For finite-dimensional unitary representations π and σ, if
[π is irreducible](hyp:hπ) and [π and σ are unitarily equivalent](hyp:hEq),
then [their multiplicity is one](goal). -/
lemma unitaryMultiplicity_eq_one_of_unitaryEquivalent (π σ : GroupUnitaryRepresentation G)
    [FiniteDimensional ℂ π.H] [FiniteDimensional ℂ σ.H]
    (hπ : π.IsIrreducible) (hEq : GroupRepresentationUnitaryEquivalent G π σ) :
    unitaryMultiplicity π σ = 1 := by
  have heq := unitaryMultiplicity_congr_unitary π π σ π
    (groupRepresentationUnitaryEquivalent_refl G π)
    (groupRepresentationUnitaryEquivalent_symm G hEq)
  exact heq.trans (unitaryMultiplicity_self_irreducible π hπ)


end Papers.PedersenFellMooreRanks

namespace Papers.PedersenFellMooreRanks
variable {G : Type} [Group G] [TopologicalSpace G]
-- @node: helper:circleCharacter-intertwiner-eq-zero-of-ne
/-- If [two continuous circle-valued characters χ and ψ are distinct](hyp:hne), then
[every continuous complex-linear intertwiner between their one-dimensional unitary
representations is zero](goal). -/
lemma circleCharacter_intertwiner_eq_zero_of_ne (χ ψ : PontryaginDual G) (hne : χ ≠ ψ)
    (T : intertwinerSpace (circleCharacterUnitaryRepresentation χ)
      (circleCharacterUnitaryRepresentation ψ)) : T = 0 := by
  let A : ℂ →L[ℂ] ℂ := T.1
  have hTi := (Classical.choose_spec (intertwinerSpace_exists
    (circleCharacterUnitaryRepresentation χ) (circleCharacterUnitaryRepresentation ψ)) T.1).mp T.2
  have hzero : A 1 = 0 := by
    by_contra hz
    apply hne
    apply PontryaginDual.ext
    intro g
    apply Subtype.ext
    have h := hTi g (1 : ℂ)
    change A ((χ g : ℂ) • (1 : ℂ)) = (ψ g : ℂ) • A 1 at h
    rw [map_smul] at h
    exact mul_right_cancel₀ hz h
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  change ∀ z : ℂ, A z = 0
  intro z
  have he : z = z • (1 : ℂ) := by simp
  rw [he, map_smul, hzero, smul_zero]

-- @node: helper:circleCharacterMultiplicity-eq-zero-of-ne
/-- If [two continuous circle-valued characters χ and ψ are distinct](hyp:hne), then
[the multiplicity between their one-dimensional unitary representations is zero](goal). -/
lemma circleCharacterMultiplicity_eq_zero_of_ne (χ ψ : PontryaginDual G) (hne : χ ≠ ψ) :
    unitaryMultiplicity (circleCharacterUnitaryRepresentation χ)
      (circleCharacterUnitaryRepresentation ψ) = 0 := by
  let : Subsingleton (intertwinerSpace (circleCharacterUnitaryRepresentation χ)
      (circleCharacterUnitaryRepresentation ψ)) := by
    apply subsingleton_of_forall_eq 0
    exact circleCharacter_intertwiner_eq_zero_of_ne χ ψ hne
  let hfd : FiniteDimensional ℂ (intertwinerSpace (circleCharacterUnitaryRepresentation χ)
      (circleCharacterUnitaryRepresentation ψ)) := inferInstance
  simp only [unitaryMultiplicity, linearDimension, if_pos hfd, Module.finrank_zero_of_subsingleton,
    Nat.cast_zero]

end Papers.PedersenFellMooreRanks




namespace Papers.PedersenFellMooreRanks

variable (B F : Type u) [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B]
  [LocallyCompactSpace B] [T2Space B] [SecondCountableTopology B]
  [Group F] [TopologicalSpace F] [DiscreteTopology F] [Finite F]
  (φ : ContinuousFiniteAction B F) (x : SemidirectCharacters B F φ)
-- @node: helper:littleGroupMultiplicity-of-stabilizer-eq
/-- If [H is contained in K](hyp:hHK), [K is contained in the stabilizer of the character
x](hyp:hK), and [K equals that stabilizer](hyp:heq), then, for irreducible unitary
representations σ of H and ρ of K, [the multiplicity between their little-group induced
representations at x equals the multiplicity between σ and the restriction of ρ to H](goal). -/
lemma littleGroupMultiplicity_of_stabilizer_eq
    (H K : Subgroup F) (hHK : H ≤ K) (hK : K ≤ semidirectStabilizer B F φ x)
    (heq : K = semidirectStabilizer B F φ x)
    (σ : GroupIrreducibleRepresentation H) (ρ : GroupIrreducibleRepresentation K) :
    unitaryMultiplicity (littleGroupInduction B F φ x K ρ.1 hK)
      (littleGroupInduction B F φ x H σ.1 (hHK.trans hK)) =
      unitaryMultiplicity σ.1
        (restrictUnitary ρ.1 (Subgroup.inclusion hHK) (continuous_subtype_val.subtype_mk _)) := by
  subst K
  exact littleGroupMultiplicity B F φ x H σ.1 ⟨hHK, σ.2⟩ ρ

end Papers.PedersenFellMooreRanks

