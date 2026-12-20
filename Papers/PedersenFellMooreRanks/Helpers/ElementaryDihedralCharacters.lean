module

public import Papers.PedersenFellMooreRanks.Helpers.ElementaryDihedralMoore
public import Mathlib.Topology.Algebra.PontryaginDual
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Rotation characters and stabilizers for the infinite dihedral group

Evaluation at the actual rotation generator is a homeomorphism from the rotation subgroup's
Pontryagin dual to the circle, with inverse z^n. The explicit reflection complement acts by
inversion, so character stabilizers are the full order-two group at z=+-1 and trivial elsewhere.
This supplies parameter and stabilizer data; a homeomorphism for the entire unitary dual is a
separate remaining assertion.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace Papers.PedersenFellMooreRanks
/-- The [rotation group](goal) consists of all integer translations in the infinite dihedral
group. -/
abbrev DihedralRotationGroup :=
  ↥(show Subgroup infiniteDihedralGroup from TauCeti.dihedralRotations 0)

/-- The [commutative group structure on the rotation group](goal) records that integer
translations commute under composition. -/
@[reducible] noncomputable instance dihedralRotationCommGroup : CommGroup DihedralRotationGroup :=
  { (inferInstance : Group DihedralRotationGroup) with
    mul_comm := fun a b ↦ (TauCeti.dihedralRotationsMulEquiv 0).injective (by simp [mul_comm]) }

/-- The [generator of the rotation group](goal) is the translation by one unit. -/
def dihedralRotationGenerator : DihedralRotationGroup :=
  ⟨DihedralGroup.r 1, TauCeti.r_mem_dihedralRotations 1⟩

/-- The [rotation exponent homomorphism](goal) assigns to each translation its signed integer
displacement; composition of translations corresponds to addition of displacements. -/
def dihedralRotationExponent : DihedralRotationGroup →* Multiplicative ℤ :=
  (show Multiplicative (ZMod 0) →* Multiplicative ℤ from
    { toFun := fun a ↦ Multiplicative.ofAdd (ZMod.castHom (dvd_refl 0) ℤ a.toAdd)
      map_one' := by simp
      map_mul' a b := by
        change Multiplicative.ofAdd ((ZMod.castHom (dvd_refl 0) ℤ) (a.toAdd + b.toAdd)) = _
        rw [map_add]
        rfl }).comp (TauCeti.dihedralRotationsMulEquiv 0).toMonoidHom

/-- For [a rotation-group element](hyp:h), [that element equals the unit translation raised to
the integer power given by its displacement](goal). -/
lemma dihedralRotation_eq_generator_zpow (h : DihedralRotationGroup) :
    h = dihedralRotationGenerator ^ (dihedralRotationExponent h).toAdd := by
  obtain ⟨i, hi⟩ := TauCeti.mem_dihedralRotations_iff.mp h.2
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective i
  apply Subtype.ext
  change (h : infiniteDihedralGroup) =
    (DihedralGroup.r 1 : DihedralGroup 0) ^ (dihedralRotationExponent h).toAdd
  rw [hi]
  have he : (dihedralRotationExponent h).toAdd = n := by
    have hh : h = ⟨DihedralGroup.r (n : ZMod 0), TauCeti.r_mem_dihedralRotations _⟩ :=
      Subtype.ext hi
    rw [hh]
    change (ZMod.castHom (dvd_refl 0) ℤ) (n : ZMod 0) = n
    exact map_intCast _ _
  rw [he, DihedralGroup.r_one_zpow]

/-- For [a point on the unit circle](hyp:z), the [associated rotation character](goal) is the
continuous homomorphism that sends a translation of integer displacement n to the n-th power of
that circle point. -/
noncomputable def dihedralRotationCharacter (z : Circle) :
    PontryaginDual DihedralRotationGroup where
  toFun h := z ^ (dihedralRotationExponent h).toAdd
  map_one' := by simp
  map_mul' h k := by
    rw [map_mul]
    change z ^ ((dihedralRotationExponent h).toAdd + (dihedralRotationExponent k).toAdd) = _
    rw [zpow_add]
  continuous_toFun := continuous_of_discreteTopology

/-- For [a point on the unit circle](hyp:z), [its associated rotation character takes that value
at the unit translation](goal). -/
lemma dihedralRotationCharacter_generator (z : Circle) :
    dihedralRotationCharacter z dihedralRotationGenerator = z := by
  change z ^ (dihedralRotationExponent dihedralRotationGenerator).toAdd = z
  change z ^ ((ZMod.castHom (dvd_refl 0) ℤ) 1) = z
  rw [map_one, zpow_one]

/-- For [a continuous circle-valued character of the rotation group](hyp:χ), [constructing a
rotation character from its value at the unit translation recovers the original character](goal). -/
lemma dihedralRotationCharacter_exhaustion (χ : PontryaginDual DihedralRotationGroup) :
    dihedralRotationCharacter (χ dihedralRotationGenerator) = χ := by
  apply PontryaginDual.ext
  intro h
  change χ dihedralRotationGenerator ^ (dihedralRotationExponent h).toAdd = χ h
  rw [← map_zpow, ← dihedralRotation_eq_generator_zpow]

/-- The [bijection between rotation characters and the unit circle](goal) sends a character to
its value at the unit translation, with inverse given by the associated rotation character. -/
noncomputable def dihedralRotationDualEquiv : PontryaginDual DihedralRotationGroup ≃ Circle where
  toFun χ := χ dihedralRotationGenerator
  invFun := dihedralRotationCharacter
  left_inv := dihedralRotationCharacter_exhaustion
  right_inv := dihedralRotationCharacter_generator

/-- [Evaluation at the unit translation is a continuous map from the space of rotation
characters to the unit circle](goal). -/
lemma dihedralRotationDualEquiv_continuous : Continuous dihedralRotationDualEquiv := by
  change Continuous (fun χ : DihedralRotationGroup →ₜ* Circle ↦ χ dihedralRotationGenerator)
  exact continuous_eval_const _

-- keep: Preserve dihedralRotationDualHomeomorph as an independent law or endpoint of the draft's concrete DihedralCharacters model/example certificate; the full examples and boundary checks remain in scope even when the classification uses another proved route.
/-- The [homeomorphism between the space of rotation characters and the unit circle](goal)
evaluates each character at the unit translation; both this bijection and its inverse are
continuous. -/
noncomputable def dihedralRotationDualHomeomorph :
    PontryaginDual DihedralRotationGroup ≃ₜ Circle :=
  dihedralRotationDualEquiv.toHomeomorphOfContinuousClosed dihedralRotationDualEquiv_continuous
    dihedralRotationDualEquiv_continuous.isClosedMap

end Papers.PedersenFellMooreRanks

namespace Papers.PedersenFellMooreRanks
open scoped IsMulCommutative

/-- The [reflection group](goal) is the subgroup of the infinite dihedral group consisting of
all integer powers of the reflection about the origin. -/
abbrev DihedralReflectionGroup := ↥(show Subgroup infiniteDihedralGroup from
  Subgroup.zpowers (DihedralGroup.sr (0 : ZMod 0)))

/-- [The reflection group has exactly two elements](goal). -/
lemma dihedralReflectionGroup_card : Nat.card DihedralReflectionGroup = 2 := by
  change Nat.card (Subgroup.zpowers (DihedralGroup.sr (0 : ZMod 0))) = 2
  rw [Nat.card_zpowers, DihedralGroup.orderOf_sr]

/-- The [finiteness structure on the reflection group](goal) records that it has finitely many
elements. -/
instance dihedralReflectionGroupFinite : Finite DihedralReflectionGroup :=
  (Nat.card_ne_zero.mp (by rw [dihedralReflectionGroup_card]; decide)).2

/-- The [continuous action of the finite reflection group on the rotation group](goal) is
conjugation inside the infinite dihedral group. -/
noncomputable def dihedralSplitAction :
    ContinuousFiniteAction DihedralRotationGroup DihedralReflectionGroup :=
  ⟨(TauCeti.dihedralRotations 0).normalizerMonoidHom.comp
    (Subgroup.inclusion ((TauCeti.dihedralRotations 0).normalizer_eq_top ▸ le_top)),
    fun _ ↦ continuous_of_discreteTopology⟩

/-- The [group isomorphism from the semidirect product of rotations and reflections to the
infinite dihedral group](goal) sends each pair to the product of its rotation and reflection
components. -/
noncomputable def dihedralSplitEquiv :
    SemidirectGroup DihedralRotationGroup DihedralReflectionGroup dihedralSplitAction ≃*
      infiniteDihedralGroup := by
  have : (show Subgroup infiniteDihedralGroup from TauCeti.dihedralRotations 0).Normal :=
    TauCeti.dihedralRotations_normal 0
  exact SemidirectProduct.mulEquivSubgroup
    (TauCeti.isComplement'_dihedralRotations_zpowers_sr (0 : ZMod 0))

/-- The [discrete topology structure on the semidirect product of rotations and reflections](goal)
records that every subset of this product is open. -/
instance dihedralSplitDiscrete : DiscreteTopology
    (SemidirectGroup DihedralRotationGroup DihedralReflectionGroup dihedralSplitAction) :=
  DiscreteTopology.of_continuous_injective
    (β := DihedralRotationGroup × DihedralReflectionGroup)
    continuous_induced_dom SemidirectProduct.equivProd.injective

-- keep: Preserve dihedralSplitEquiv_continuous as an independent law or endpoint of the draft's concrete DihedralCharacters model/example certificate; the full examples and boundary checks remain in scope even when the classification uses another proved route.
/-- [The group isomorphism from the semidirect product of rotations and reflections to the
infinite dihedral group is continuous](goal). -/
lemma dihedralSplitEquiv_continuous : Continuous dihedralSplitEquiv :=
  continuous_of_discreteTopology

/-- The [generator of the reflection group](goal) is the reflection about the origin. -/
def dihedralReflectionGenerator : DihedralReflectionGroup :=
  ⟨DihedralGroup.sr 0, Subgroup.mem_zpowers _⟩

/-- For [a rotation-group element](hyp:h), [the action of the reflection generator sends that
element to its inverse](goal). -/
lemma dihedralSplit_reflection_inverts (h : DihedralRotationGroup) :
    dihedralSplitAction.1 dihedralReflectionGenerator h = h⁻¹ := by
  change MulAut.conjNormal (DihedralGroup.sr (0 : ZMod 0)) h = h⁻¹
  exact TauCeti.conjNormal_eq_inv_of_notMem_dihedralRotations
    (TauCeti.sr_notMem_dihedralRotations 0) h

/-- For [a point on the unit circle](hyp:z), [the reflection generator sends its associated
rotation character to the character associated with the inverse circle point](goal). -/
lemma dihedralRotationCharacter_reflection (z : Circle) :
    dualAction DihedralRotationGroup DihedralReflectionGroup dihedralSplitAction
      dihedralReflectionGenerator (dihedralRotationCharacter z) =
        dihedralRotationCharacter z⁻¹ := by
  apply PontryaginDual.ext
  intro h
  have hact : (dualAction DihedralRotationGroup DihedralReflectionGroup dihedralSplitAction
      dihedralReflectionGenerator (dihedralRotationCharacter z)) h =
      dihedralRotationCharacter z
        (dihedralSplitAction.1 dihedralReflectionGenerator⁻¹ h) :=
    Classical.choose_spec (dualAction_exists DihedralRotationGroup
      DihedralReflectionGroup dihedralSplitAction) dihedralReflectionGenerator
      (dihedralRotationCharacter z) h
  rw [hact]
  have hs : dihedralReflectionGenerator⁻¹ = dihedralReflectionGenerator := by
    apply Subtype.ext
    exact DihedralGroup.inv_sr _
  rw [hs, dihedralSplit_reflection_inverts, map_inv]
  change (z ^ (dihedralRotationExponent h).toAdd)⁻¹ =
    z⁻¹ ^ (dihedralRotationExponent h).toAdd
  exact (inv_zpow z (dihedralRotationExponent h).toAdd).symm

end Papers.PedersenFellMooreRanks

namespace Papers.PedersenFellMooreRanks
/-- [Distinct points on the unit circle give distinct rotation characters](goal). -/
lemma dihedralRotationCharacter_injective : Function.Injective dihedralRotationCharacter := by
  intro z w h
  have he := congrArg (fun χ : PontryaginDual DihedralRotationGroup ↦
    χ dihedralRotationGenerator) h
  simpa only [dihedralRotationCharacter_generator] using he

/-- For [an element of the reflection group](hyp:k), [it is either the identity or the reflection
generator](goal). -/
lemma dihedralReflectionGroup_cases (k : DihedralReflectionGroup) :
    k = 1 ∨ k = dihedralReflectionGenerator := by
  rcases TauCeti.mem_zpowers_dihedralSr_iff.mp k.2 with h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Subtype.ext h)

/-- For [a point on the unit circle](hyp:z), if [the point equals its inverse](hyp:hz), then
[every element of the reflection group fixes its associated rotation character](goal). -/
lemma dihedralStabilizer_top (z : Circle) (hz : z = z⁻¹) :
    semidirectStabilizer DihedralRotationGroup DihedralReflectionGroup dihedralSplitAction
      (dihedralRotationCharacter z) = ⊤ := by
  apply eq_top_iff.mpr
  intro k _
  change (dualAction DihedralRotationGroup DihedralReflectionGroup dihedralSplitAction k
    (dihedralRotationCharacter z)) = dihedralRotationCharacter z
  rcases dihedralReflectionGroup_cases k with rfl | rfl
  · exact congrArg
      (fun a : MulAut (PontryaginDual DihedralRotationGroup) ↦ a (dihedralRotationCharacter z))
      (dualAction DihedralRotationGroup DihedralReflectionGroup dihedralSplitAction).map_one
  · rw [dihedralRotationCharacter_reflection, ← hz]

/-- For [a point on the unit circle](hyp:z), if [the point differs from its inverse](hyp:hz), then
[the identity is the only element of the reflection group fixing its associated rotation
character](goal). -/
lemma dihedralStabilizer_bot (z : Circle) (hz : z ≠ z⁻¹) :
    semidirectStabilizer DihedralRotationGroup DihedralReflectionGroup dihedralSplitAction
      (dihedralRotationCharacter z) = ⊥ := by
  apply eq_bot_iff.mpr
  intro k hk
  change k = 1
  change (dualAction DihedralRotationGroup DihedralReflectionGroup dihedralSplitAction k
    (dihedralRotationCharacter z)) = dihedralRotationCharacter z at hk
  rcases dihedralReflectionGroup_cases k with h | rfl
  · exact h
  · rw [dihedralRotationCharacter_reflection] at hk
    exact False.elim (hz (dihedralRotationCharacter_injective hk).symm)

-- keep: Preserve dihedralStabilizer_index as an independent law or endpoint of the draft's concrete DihedralCharacters model/example certificate; the full examples and boundary checks remain in scope even when the classification uses another proved route.
/-- For [a point on the unit circle](hyp:z), [the subgroup of reflections fixing its associated
rotation character has index one if the point equals its inverse, and index two if the point
differs from its inverse](goal). -/
lemma dihedralStabilizer_index (z : Circle) :
    (z = z⁻¹ → (semidirectStabilizer DihedralRotationGroup DihedralReflectionGroup
      dihedralSplitAction (dihedralRotationCharacter z)).index = 1) ∧
    (z ≠ z⁻¹ → (semidirectStabilizer DihedralRotationGroup DihedralReflectionGroup
      dihedralSplitAction (dihedralRotationCharacter z)).index = 2) := by
  constructor
  · intro hz
    rw [dihedralStabilizer_top z hz, Subgroup.index_top]
  · intro hz
    rw [dihedralStabilizer_bot z hz, Subgroup.index_bot, dihedralReflectionGroup_card]

end Papers.PedersenFellMooreRanks
