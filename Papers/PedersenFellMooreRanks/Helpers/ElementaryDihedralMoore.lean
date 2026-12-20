module

public import Papers.PedersenFellMooreRanks.Helpers.ElementaryDihedral
public import Papers.PedersenFellMooreRanks.Helpers.Semidirect
public import Papers.PedersenFellMooreRanks.Helpers.External.TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

/-!
# The infinite dihedral group is a Moore group

The actual rotation subgroup is infinite cyclic and is complemented by a reflection subgroup
of order two. Its discrete topological semidirect product is the original dihedral group.
The already cited finite-extension theorem therefore applies without a new literature axiom.
-/

@[expose] public section

namespace Papers.PedersenFellMooreRanks
universe u
/-- For [a group A with a topology](hyp:A), [a group B with a topology](hyp:B), and [a group
homomorphism f from A to B](hyp:f), if [f is continuous](hyp:hf), [f is onto](hyp:hs), and
[every irreducible continuous unitary representation of A is finite-dimensional](hyp:hA),
then [every irreducible continuous unitary representation of B is finite-dimensional](goal). -/
theorem isMooreGroup_of_continuous_surjective
    {A B : Type u} [Group A] [Group B] [TopologicalSpace A] [TopologicalSpace B]
    (f : A →* B) (hf : Continuous f) (hs : Function.Surjective f) (hA : IsMooreGroup A) :
    IsMooreGroup B := by
  intro π
  let σ : GroupUnitaryRepresentation A := {
    H := π.1.H
    op := fun a ↦ π.1.op (f a)
    map_one := by simpa using π.1.map_one
    map_mul := fun a b ↦ by simpa using π.1.map_mul (f a) (f b)
    isUnitary := fun a ↦ π.1.isUnitary (f a)
    stronglyContinuous := fun v ↦ (π.1.stronglyContinuous v).comp hf }
  have hi : σ.IsIrreducible := by
    refine ⟨π.2.1, ?_⟩
    intro W hW hInv
    apply π.2.2 W hW
    intro b v hv
    obtain ⟨a, rfl⟩ := hs b
    exact hInv a v hv
  exact hA ⟨σ, hi⟩

open scoped IsMulCommutative
/-- [Every irreducible continuous unitary representation of the infinite dihedral group
is finite-dimensional, so this group has the Moore property](goal). -/
theorem infiniteDihedral_isMoore : IsMooreGroup infiniteDihedralGroup := by
  let H : Subgroup infiniteDihedralGroup := TauCeti.dihedralRotations 0
  let K : Subgroup infiniteDihedralGroup := Subgroup.zpowers (DihedralGroup.sr 0)
  have : H.Normal := TauCeti.dihedralRotations_normal 0
  have : IsCyclic H := TauCeti.isCyclic_dihedralRotations 0
  let : CommGroup H := inferInstance
  have : Countable (ZMod 0) := ZMod.intCast_surjective.countable
  have : Countable (Multiplicative (ZMod 0)) :=
    inferInstanceAs (Countable (ZMod 0))
  have : Countable H :=
    Countable.of_equiv _ (TauCeti.dihedralRotationsMulEquiv 0).symm.toEquiv
  have : SecondCountableTopology H :=
    DiscreteTopology.secondCountableTopology_of_countable
  have hK : Nat.card K = 2 := by
    change Nat.card (Subgroup.zpowers (DihedralGroup.sr (0 : ZMod 0))) = 2
    rw [Nat.card_zpowers, DihedralGroup.orderOf_sr]
  have : Finite K := (Nat.card_ne_zero.mp (by omega : Nat.card K ≠ 0)).2
  let ψ : K →* MulAut H :=
    H.normalizerMonoidHom.comp (Subgroup.inclusion (H.normalizer_eq_top ▸ le_top))
  let φ : ContinuousFiniteAction H K := ⟨ψ, fun _ ↦ continuous_of_discreteTopology⟩
  let S := SemidirectGroup H K φ
  have : DiscreteTopology S :=
    DiscreteTopology.of_continuous_injective (β := H × K) continuous_induced_dom
      SemidirectProduct.equivProd.injective
  let e : S ≃* infiniteDihedralGroup :=
    SemidirectProduct.mulEquivSubgroup (TauCeti.isComplement'_dihedralRotations_zpowers_sr
      (0 : ZMod 0))
  exact isMooreGroup_of_continuous_surjective e.toMonoidHom continuous_of_discreteTopology
    e.surjective (semidirectGroup_moore H K φ)
end Papers.PedersenFellMooreRanks
