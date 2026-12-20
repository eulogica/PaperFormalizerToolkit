module
public import Papers.PedersenFellMooreRanks.Helpers.InducedCore
public import Papers.PedersenFellMooreRanks.T6

/-!
# Actual character weight spaces and their stabilizer constituents

A vector witnessing liesOver gives a nonzero character weight space, invariant under each
subgroup of the character stabilizer. The proved finite-dimensional contained-constituent
theorem supplies an irreducible stabilizer-subgroup representation and an intertwining
linear isometry whose entire image has the prescribed character. No exhaustion is assumed.
-/

@[expose] public section

universe u
namespace Papers.PedersenFellMooreRanks
open Set
open scoped Topology InnerProductSpace
variable (B F : Type u) [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B]
  [LocallyCompactSpace B] [T2Space B] [SecondCountableTopology B]
  [Group F] [TopologicalSpace F] [DiscreteTopology F] [Finite F]
  (φ : ContinuousFiniteAction B F)

/-- For [the abelian group](hyp:B), [the finite group](hyp:F), [its continuous action](hyp:φ),
[a unitary representation of their semidirect product](hyp:π), and [a character of the abelian
group](hyp:x), the [character weight space](goal) consists of the vectors on which every abelian
group element acts by multiplication by its character value. -/
def semidirectCharacterWeightSpace (π : GroupUnitaryRepresentation (SemidirectGroup B F φ))
    (x : SemidirectCharacters B F φ) : Submodule ℂ π.H where
  carrier := {ξ | ∀ b : B, π.op (SemidirectProduct.inl b) ξ = (x b : ℂ) • ξ}
  zero_mem' := by simp
  add_mem' := by
    intro ξ η hξ hη b
    rw [map_add, hξ b, hη b, smul_add]
  smul_mem' := by
    intro c ξ hξ b
    rw [map_smul, hξ b, smul_comm]

/-- If [the finite-group element fixes the character](hyp:hf), then [evaluating the character
after applying the inverse element's action to an abelian group element gives the original
character value](goal). -/
lemma semidirectCharacter_stabilizer_eval (x : SemidirectCharacters B F φ)
    (f : F) (hf : f ∈ semidirectStabilizer B F φ x) (b : B) :
    x (φ.1 f⁻¹ b) = x b := by
  change dualAction B F φ f x = x at hf
  exact (Classical.choose_spec (dualAction_exists B F φ) f x b).symm.trans
    (congrArg (fun χ : SemidirectCharacters B F φ ↦ χ b) hf)

/-- If [the subgroup fixes the character](hyp:hH) and [the vector belongs to its character weight
space](hyp:hξ), then [acting on the vector by the given subgroup element keeps it in that weight
space](goal). -/
lemma semidirectCharacterWeightSpace_invariant
    (π : GroupUnitaryRepresentation (SemidirectGroup B F φ))
    (x : SemidirectCharacters B F φ) (H : Subgroup F)
    (hH : H ≤ semidirectStabilizer B F φ x)
    (f : H) (ξ : π.H) (hξ : ξ ∈ semidirectCharacterWeightSpace B F φ π x) :
    π.op (SemidirectProduct.inr f.1) ξ ∈ semidirectCharacterWeightSpace B F φ π x := by
  intro b
  have hprod : (SemidirectProduct.inl b : SemidirectGroup B F φ) *
      SemidirectProduct.inr f.1 = SemidirectProduct.inr f.1 *
        SemidirectProduct.inl (φ.1 f.1⁻¹ b) := by
    ext <;> simp
  calc
    _ = π.op (SemidirectProduct.inl b * SemidirectProduct.inr f.1) ξ :=
      (congrArg (fun T : π.H →L[ℂ] π.H ↦ T ξ) (π.map_mul _ _)).symm
    _ = π.op (SemidirectProduct.inr f.1 * SemidirectProduct.inl (φ.1 f.1⁻¹ b)) ξ :=
      congrArg (fun g : SemidirectGroup B F φ ↦ π.op g ξ) hprod
    _ = π.op (SemidirectProduct.inr f.1)
        (π.op (SemidirectProduct.inl (φ.1 f.1⁻¹ b)) ξ) :=
      congrArg (fun T : π.H →L[ℂ] π.H ↦ T ξ) (π.map_mul _ _)
    _ = π.op (SemidirectProduct.inr f.1) ((x (φ.1 f.1⁻¹ b) : ℂ) • ξ) :=
      congrArg (π.op (SemidirectProduct.inr f.1)) (hξ _)
    _ = (x b : ℂ) • π.op (SemidirectProduct.inr f.1) ξ := by
      rw [map_smul, semidirectCharacter_stabilizer_eval B F φ x f.1 (hH f.2) b]

omit [IsTopologicalGroup B] [LocallyCompactSpace B] [T2Space B] [SecondCountableTopology B]
  [DiscreteTopology F] [Finite F] in
/-- If [the irreducible representation lies over the character](hyp:hx), then [the corresponding
character weight space contains a nonzero vector](goal). -/
lemma semidirectCharacterWeightSpace_ne_bot
    (π : GroupIrreducibleRepresentation (SemidirectGroup B F φ))
    (x : SemidirectCharacters B F φ) (hx : liesOver B F φ π x) :
    semidirectCharacterWeightSpace B F φ π.1 x ≠ ⊥ := by
  obtain ⟨ξ, hξ, hχ⟩ := hx
  intro hbot
  have hmem : ξ ∈ semidirectCharacterWeightSpace B F φ π.1 x := hχ
  rw [hbot] at hmem
  exact hξ hmem


/-- If [a finite-dimensional irreducible representation lies over the character](hyp:hx) and
[the subgroup fixes that character](hyp:hH), then [there is an irreducible representation of the
subgroup and a linear isometric embedding into the original representation that intertwines the
subgroup actions and whose entire image transforms under the abelian group by that character](goal). -/
lemma semidirect_exists_weight_constituent_of_finiteDimensional
    (π : GroupIrreducibleRepresentation (SemidirectGroup B F φ))
    [FiniteDimensional ℂ π.1.H]
    (x : SemidirectCharacters B F φ) (hx : liesOver B F φ π x)
    (H : Subgroup F) (hH : H ≤ semidirectStabilizer B F φ x) :
    ∃ σ : GroupIrreducibleRepresentation H, ∃ U : σ.1.H →ₗᵢ[ℂ] π.1.H,
      (∀ h ξ, U (σ.1.op h ξ) = π.1.op (SemidirectProduct.inr h.1) (U ξ)) ∧
      (∀ ξ b, π.1.op (SemidirectProduct.inl b) (U ξ) = (x b : ℂ) • U ξ) := by
  let πF : GroupUnitaryRepresentation F :=
    restrictUnitary π.1 SemidirectProduct.inr continuous_of_discreteTopology
  let W := semidirectCharacterWeightSpace B F φ π.1 x
  have hW : W ≠ ⊥ := semidirectCharacterWeightSpace_ne_bot B F φ π x hx
  have hWinv : ∀ h : H, ∀ ξ : πF.H, ξ ∈ W → πF.op h.1 ξ ∈ W := by
    intro h ξ hξ
    exact semidirectCharacterWeightSpace_invariant B F φ π.1 x H hH h ξ hξ
  let : FiniteDimensional ℂ πF.H := inferInstanceAs (FiniteDimensional ℂ π.1.H)
  obtain ⟨σ, U, hUW, hU⟩ := exists_irreducible_constituent_in_submodule F πF H W hW hWinv
  exact ⟨σ, U, hU, fun ξ b ↦ hUW ξ b⟩

/-- If [an irreducible representation lies over the character](hyp:hx) and [the subgroup fixes
that character](hyp:hH), then [there is an irreducible representation of the subgroup and a linear
isometric embedding into the original representation that intertwines the subgroup actions and
whose entire image transforms under the abelian group by that character](goal). -/
lemma semidirect_exists_weight_constituent
    (π : GroupIrreducibleRepresentation (SemidirectGroup B F φ))
    (x : SemidirectCharacters B F φ) (hx : liesOver B F φ π x)
    (H : Subgroup F) (hH : H ≤ semidirectStabilizer B F φ x) :
    ∃ σ : GroupIrreducibleRepresentation H, ∃ U : σ.1.H →ₗᵢ[ℂ] π.1.H,
      (∀ h ξ, U (σ.1.op h ξ) = π.1.op (SemidirectProduct.inr h.1) (U ξ)) ∧
      (∀ ξ b, π.1.op (SemidirectProduct.inl b) (U ξ) = (x b : ℂ) • U ξ) := by
  let : FiniteDimensional ℂ π.1.H := semidirectGroup_moore B F φ π
  exact semidirect_exists_weight_constituent_of_finiteDimensional B F φ π x hx H hH

end Papers.PedersenFellMooreRanks
