module
public import Papers.PedersenFellMooreRanks.Helpers.LittleGroupMultiplicity

/-!
# A nonzero map from actual little-group induction into a representation

An intertwining isometry into the prescribed B-character weight space extends to the actual
B semidirect H representation. Inverse finite-index Frobenius reciprocity and the checked
coinduction carrier equivalence give a nonzero G-intertwiner from littleGroupInduction.
Finite-dimensionality of the inducing finite-group irrep makes this map continuous.
The target representation is arbitrary; neither irreducibility nor exhaustion is assumed.
-/

@[expose] public section

universe u
namespace Papers.PedersenFellMooreRanks
open Set
variable (B F : Type u) [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B]
  [LocallyCompactSpace B] [T2Space B] [SecondCountableTopology B]
  [Group F] [TopologicalSpace F] [DiscreteTopology F] [Finite F]
  (φ : ContinuousFiniteAction B F) (x : SemidirectCharacters B F φ) (H : Subgroup F)
  (hH : H ≤ semidirectStabilizer B F φ x)
  (σ : GroupIrreducibleRepresentation H)
  (π : GroupUnitaryRepresentation (SemidirectGroup B F φ))
  (U : σ.1.H →ₗᵢ[ℂ] π.H)
  (hU : ∀ h ξ, U (σ.1.op h ξ) = π.op (SemidirectProduct.inr h.1) (U ξ))
  (hχ : ∀ ξ b, π.op (SemidirectProduct.inl b) (U ξ) = (x b : ℂ) • U ξ)

/-- For [an abelian group B](hyp:B), [a finite group F](hyp:F),
[a continuous action of F on B](hyp:φ), [a character x of B](hyp:x),
[a subgroup H of F](hyp:H) that [fixes x](hyp:hH),
[an irreducible unitary representation σ of H](hyp:σ),
[a unitary representation π of the semidirect product](hyp:π), and
[a complex-linear isometry U from the space of σ into the space of π](hyp:U),
if [U respects the H actions](hyp:hU) and [B acts on its image through the character x](hyp:hχ),
the [intertwiner from the character-twisted extension of σ into the restriction of π](goal)
is the linear map underlying U. -/
noncomputable def littleGroupWeightIntertwiner :
    (littleGroupAlgebraicExtension B F φ x H σ.1 hH).IntertwiningMap
      ((unitaryToCont π).toRepresentation.comp (littleGroupPreimage B F φ H).subtype) where
  toLinearMap := U.toLinearMap
  isIntertwining' g := by
    apply LinearMap.ext
    intro ξ
    let h : H := ⟨g.1.right, g.2⟩
    change U ((x g.1.left : ℂ) • σ.1.op h ξ) = π.op g.1 (U ξ)
    calc
      _ = (x g.1.left : ℂ) • U (σ.1.op h ξ) := map_smul U _ _
      _ = π.op (SemidirectProduct.inl g.1.left) (U (σ.1.op h ξ)) := (hχ _ _).symm
      _ = π.op (SemidirectProduct.inl g.1.left)
          (π.op (SemidirectProduct.inr g.1.right) (U ξ)) :=
        congrArg (π.op (SemidirectProduct.inl g.1.left)) (hU h ξ)
      _ = π.op (SemidirectProduct.inl g.1.left * SemidirectProduct.inr g.1.right) (U ξ) :=
        (congrArg (fun T : π.H →L[ℂ] π.H ↦ T (U ξ)) (π.map_mul _ _)).symm
      _ = _ := congrArg (fun g : SemidirectGroup B F φ ↦ π.op g (U ξ))
        (SemidirectProduct.inl_left_mul_inr_right g.1)

/-- If H fixes x, the isometry U respects the H actions, and
B acts on its image through x, then
[the intertwiner obtained from U and the character-twisted extension of σ is nonzero](goal). -/
lemma littleGroupWeightIntertwiner_ne_zero :
    littleGroupWeightIntertwiner B F φ x H hH σ π U hU hχ ≠ 0 := by
  let : Nontrivial σ.1.H := σ.2.1
  obtain ⟨ξ, hξ⟩ := exists_ne (0 : σ.1.H)
  intro hz
  have hval := congrArg (fun T ↦ T ξ) hz
  change U ξ = 0 at hval
  exact hξ (U.injective (hval.trans (map_zero U).symm))

include U hU hχ in
/-- If H fixes x, the isometry U respects the H actions, and
B acts on its image through x, then [there is a nonzero continuous complex-linear
map from the little-group induction of σ into π that intertwines every group element](goal). -/
lemma exists_nonzero_littleGroup_to_representation :
    ∃ T : (littleGroupInduction B F φ x H σ.1 hH).H →L[ℂ] π.H,
      T ≠ 0 ∧ ∀ g ξ, T ((littleGroupInduction B F φ x H σ.1 hH).op g ξ) = π.op g (T ξ) := by
  let : (littleGroupPreimage B F φ H).FiniteIndex := littleGroupPreimage_finiteIndex B F φ H
  let e := algebraicFiniteIndexCoindHomEquiv (littleGroupPreimage B F φ H)
    (littleGroupAlgebraicExtension B F φ x H σ.1 hH) (unitaryToCont π).toRepresentation
  let j := littleGroupWeightIntertwiner B F φ x H hH σ π U hU hχ
  have hj : j ≠ 0 := littleGroupWeightIntertwiner_ne_zero B F φ x H hH σ π U hU hχ
  let S := e.symm j
  have hS : S ≠ 0 := by
    intro hzero
    exact hj (e.symm.injective (hzero.trans (map_zero e.symm).symm))
  let E := littleGroupCoindEquiv B F φ x H σ.1 hH
  let A := S.comp E.toIntertwiningMap
  have hA : A ≠ 0 := by
    intro hzero
    apply hS
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro f
    obtain ⟨ξ, rfl⟩ := E.surjective f
    exact congrArg (fun T ↦ T ξ) hzero
  let : FiniteDimensional ℂ σ.1.H := finiteGroupUnitary_finiteDimensional σ.1 σ.2
  let : FiniteDimensional ℂ (inducedCovariantSpace F H σ.1) :=
    inducedCovariantSpace_finiteDimensional F H σ.1
  let : FiniteDimensional ℂ (littleGroupInduction B F φ x H σ.1 hH).H := by
    change FiniteDimensional ℂ (inducedCovariantSpace F H σ.1)
    infer_instance
  let T : (littleGroupInduction B F φ x H σ.1 hH).H →L[ℂ] π.H :=
    A.toLinearMap.toContinuousLinearMap
  refine ⟨T, ?_, ?_⟩
  · intro hzero
    apply hA
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro ξ
    exact congrArg (fun T ↦ T ξ) hzero
  · intro g ξ
    exact LinearMap.congr_fun (A.isIntertwining' g) ξ

end Papers.PedersenFellMooreRanks
