module

public import Papers.PedersenFellMooreRanks.Helpers.ElementaryDihedralModels

/-!
# The four one-dimensional endpoint representations

At a real circle parameter z=+-1, the translation character is z and the reflection character
is independently +-1. These are genuine unitary irreducibles on the complex line, and they are
equivalent exactly when both signs agree. The explicit endpoint matrix model has independent,
spanning, orthogonal eigenlines carrying the two different reflection characters.
-/

@[expose] public section

namespace Papers.PedersenFellMooreRanks
/-- For [a unit complex translation parameter](hyp:z) and [a unit complex reflection
parameter](hyp:e), with [the first equal to its inverse](hyp:hz) and
[the second equal to its inverse](hyp:he), the [endpoint homomorphism into the unit
circle](goal) assigns [the translation parameter to the integer power n to translation by
n](step:1) and [the reflection parameter times that power to reflection followed by translation
by n](step:2). -/
noncomputable def dihedralEndpointHom (z e : Circle) (hz : z = z⁻¹) (he : e = e⁻¹) :
    DihedralGroup 0 →* Circle := by
  have he2 : e * e = 1 := by
    calc e * e = e⁻¹ * e := congrArg (fun w : Circle ↦ w * e) he
         _ = 1 := inv_mul_cancel e
  refine {
    toFun := fun g ↦ match g with
      | DihedralGroup.r n => z ^ dihedralExponent n
      | DihedralGroup.sr n => e * z ^ dihedralExponent n
    map_one' := ?_
    map_mul' := ?_ }
  · change z ^ dihedralExponent 0 = 1
    rw [map_zero, zpow_zero]
  · rintro (i | i) (j | j)
    · change z ^ dihedralExponent (i + j) = z ^ dihedralExponent i * z ^ dihedralExponent j
      rw [map_add, zpow_add]
    · change e * z ^ dihedralExponent (j - i) =
        z ^ dihedralExponent i * (e * z ^ dihedralExponent j)
      rw [sub_eq_add_neg, map_add, map_neg, zpow_add, dihedralEndpoint_zpow_neg z hz]
      ac_rfl
    · change e * z ^ dihedralExponent (i + j) =
        (e * z ^ dihedralExponent i) * z ^ dihedralExponent j
      rw [map_add, zpow_add, mul_assoc]
    · change z ^ dihedralExponent (j - i) =
        (e * z ^ dihedralExponent i) * (e * z ^ dihedralExponent j)
      rw [sub_eq_add_neg, map_add, map_neg, zpow_add, dihedralEndpoint_zpow_neg z hz]
      calc
        _ = (e * e) * (z ^ dihedralExponent j * z ^ dihedralExponent i) := by rw [he2, one_mul]
        _ = _ := by ac_rfl

/-- For [a unit complex translation parameter](hyp:z) and [a unit complex reflection
parameter](hyp:e), with [the first equal to its inverse](hyp:hz) and
[the second equal to its inverse](hyp:he), the [continuous endpoint character](goal) is the
character of the infinite dihedral group assigning those values to translation and reflection. -/
noncomputable def dihedralEndpointCharacter (z e : Circle) (hz : z = z⁻¹) (he : e = e⁻¹) :
    PontryaginDual infiniteDihedralGroup where
  toMonoidHom := dihedralEndpointHom z e hz he
  continuous_toFun := continuous_of_discreteTopology

/-- If [the translation parameter equals its inverse](hyp:hz) and
[the reflection parameter equals its inverse](hyp:he), then
[the endpoint character evaluated at translation is the translation parameter](goal). -/
lemma dihedralEndpointCharacter_translation (z e : Circle) (hz : z = z⁻¹) (he : e = e⁻¹) :
    dihedralEndpointCharacter z e hz he dihedralTranslation = z := by
  change z ^ dihedralExponent 1 = z
  rw [map_one, zpow_one]

/-- If [the translation parameter equals its inverse](hyp:hz) and
[the reflection parameter equals its inverse](hyp:he), then
[the endpoint character evaluated at reflection is the reflection parameter](goal). -/
lemma dihedralEndpointCharacter_reflection (z e : Circle) (hz : z = z⁻¹) (he : e = e⁻¹) :
    dihedralEndpointCharacter z e hz he dihedralReflection = e := by
  change e * z ^ dihedralExponent 0 = e
  rw [map_zero, zpow_zero, mul_one]

/-- For [a continuous unit-circle-valued character of the infinite dihedral group](hyp:χ),
the [associated representation on the complex line](goal) lets each group element act by
multiplication by its character value. -/
noncomputable def characterContModel (χ : PontryaginDual infiniteDihedralGroup) :
    ContRepresentation ℂ infiniteDihedralGroup ℂ := .ofMonoidHom {
  toFun := fun g ↦ (χ g : ℂ) • (1 : ℂ →L[ℂ] ℂ)
  map_one' := by simp
  map_mul' g h := by
    ext
    simp [mul_smul, mul_comm] }

/-- [The representation on the complex line associated with any continuous unit-circle-valued
character of the infinite dihedral group is unitary](goal). -/
lemma characterContModel_unitary (χ : PontryaginDual infiniteDihedralGroup) :
    (characterContModel χ).IsUnitary := by
  apply (ContRepresentation.isUnitary_iff_norm_map _).mpr
  intro g v
  change ‖(χ g : ℂ) * v‖ = ‖v‖
  rw [norm_mul, Circle.norm_coe, one_mul]

/-- [The operators of the complex-line representation associated with a continuous
unit-circle-valued character depend continuously on the group element](goal). -/
lemma characterContModel_continuous (χ : PontryaginDual infiniteDihedralGroup) :
    Continuous (characterContModel χ) := by
  change Continuous (fun g : infiniteDihedralGroup ↦ (χ g : ℂ) • (1 : ℂ →L[ℂ] ℂ))
  exact (continuous_subtype_val.comp χ.continuous).smul continuous_const

/-- [The complex-line representation associated with any continuous unit-circle-valued character
of the infinite dihedral group is irreducible](goal). -/
lemma characterContModel_irreducible (χ : PontryaginDual infiniteDihedralGroup) :
    (characterContModel χ).toRepresentation.IsIrreducible := by
  refine { eq_bot_or_eq_top := fun W ↦ ?_ }
  rcases eq_bot_or_eq_top W.toSubmodule with hb | ht
  · left
    exact Subrepresentation.toSubmodule_injective
      (hb.trans (Subrepresentation.toSubmodule_bot _).symm)
  · right
    exact Subrepresentation.toSubmodule_injective
      (ht.trans (Subrepresentation.toSubmodule_top _).symm)

/-- For [a unit complex translation parameter](hyp:z) and [a unit complex reflection
parameter](hyp:e), with [the first equal to its inverse](hyp:hz) and
[the second equal to its inverse](hyp:he), the [irreducible unitary endpoint
representation](goal) acts on the complex line by multiplication by the endpoint character. -/
noncomputable def dihedralEndpointIrreducible (z e : Circle)
    (hz : z = z⁻¹) (he : e = e⁻¹) :
    GroupIrreducibleRepresentation infiniteDihedralGroup :=
  ⟨contUnitaryToPaper _ (characterContModel_continuous (dihedralEndpointCharacter z e hz he))
      (characterContModel_unitary _),
    contUnitaryToPaper_irreducible _ (characterContModel_continuous _)
      (characterContModel_unitary _) (characterContModel_irreducible _)⟩

/-- If [the translation parameter equals its inverse](hyp:hz) and
[the reflection parameter equals its inverse](hyp:he), then
[the corresponding irreducible endpoint representation has complex dimension one](goal). -/
lemma dihedralEndpointIrreducible_finrank (z e : Circle)
    (hz : z = z⁻¹) (he : e = e⁻¹) :
    Module.finrank ℂ (dihedralEndpointIrreducible z e hz he).1.H = 1 := by
  change Module.finrank ℂ ℂ = 1
  simp

end Papers.PedersenFellMooreRanks

namespace Papers.PedersenFellMooreRanks
/-- If [the translation parameter equals its inverse](hyp:hz) and
[the reflection parameter equals its inverse](hyp:he), then
[each group element acts in the endpoint representation by multiplying the input complex number
by the endpoint character evaluated at that element](goal). -/
lemma dihedralEndpointIrreducible_op (z e : Circle) (hz : z = z⁻¹) (he : e = e⁻¹)
    (g : infiniteDihedralGroup) (v : ℂ) :
    (dihedralEndpointIrreducible z e hz he).1.op g v =
      (dihedralEndpointCharacter z e hz he g : ℂ) * v := rfl

/-- Suppose [the first translation parameter equals its inverse](hyp:hz),
[the first reflection parameter equals its inverse](hyp:he),
[the second translation parameter equals its inverse](hyp:hw), and
[the second reflection parameter equals its inverse](hyp:hf).
Then [the two endpoint representations are unitarily equivalent
if and only if their translation parameters agree and their reflection parameters agree](goal). -/
theorem dihedralEndpointIrreducible_equivalent_iff
    (z e w f : Circle) (hz : z = z⁻¹) (he : e = e⁻¹) (hw : w = w⁻¹) (hf : f = f⁻¹) :
    GroupRepresentationUnitaryEquivalent infiniteDihedralGroup
      (dihedralEndpointIrreducible z e hz he).1 (dihedralEndpointIrreducible w f hw hf).1 ↔
        z = w ∧ e = f := by
  constructor
  · rintro ⟨U, hU⟩
    let V : ℂ ≃ₗᵢ[ℂ] ℂ := U
    have hUn : V (1 : ℂ) ≠ 0 := by
      intro h
      have h1 := V.injective (h.trans V.map_zero.symm)
      exact one_ne_zero h1
    have hχ (g : infiniteDihedralGroup) :
        (dihedralEndpointCharacter z e hz he g : ℂ) =
          (dihedralEndpointCharacter w f hw hf g : ℂ) := by
      apply mul_right_cancel₀ hUn
      have h := hU g (1 : ℂ)
      change V ((dihedralEndpointCharacter z e hz he g : ℂ) * 1) =
        (dihedralEndpointCharacter w f hw hf g : ℂ) * V 1 at h
      rw [mul_one] at h
      have hm : V (dihedralEndpointCharacter z e hz he g : ℂ) =
          (dihedralEndpointCharacter z e hz he g : ℂ) * V 1 := by
        simpa only [smul_eq_mul, mul_one] using V.map_smul
          (dihedralEndpointCharacter z e hz he g : ℂ) (1 : ℂ)
      exact hm.symm.trans h
    constructor
    · apply Circle.coe_injective
      simpa only [dihedralEndpointCharacter_translation] using hχ dihedralTranslation
    · apply Circle.coe_injective
      simpa only [dihedralEndpointCharacter_reflection] using hχ dihedralReflection
  · rintro ⟨rfl, rfl⟩
    exact groupRepresentationUnitaryEquivalent_refl _ _

end Papers.PedersenFellMooreRanks

namespace Papers.PedersenFellMooreRanks
/-- If [the translation parameter equals its inverse](hyp:hz) and
[the reflection parameter equals its inverse](hyp:he), then
[the endpoint character of translation by an integer n is the translation parameter raised to
the power n](goal). -/
lemma dihedralEndpointCharacter_r (z e : Circle) (hz : z = z⁻¹) (he : e = e⁻¹)
    (n : ZMod 0) :
    dihedralEndpointCharacter z e hz he (DihedralGroup.r n) = z ^ dihedralExponent n := rfl

/-- If [the translation parameter equals its inverse](hyp:hz) and
[the reflection parameter equals its inverse](hyp:he), then
[the endpoint character of reflection followed algebraically by translation by an integer n is
the reflection parameter times the translation parameter raised to the power n](goal). -/
lemma dihedralEndpointCharacter_sr (z e : Circle) (hz : z = z⁻¹) (he : e = e⁻¹)
    (n : ZMod 0) :
    dihedralEndpointCharacter z e hz he (DihedralGroup.sr n) = e * z ^ dihedralExponent n := rfl

-- keep: Preserve dihedralEndpointModel_character_lines as an independent law or endpoint of the draft's concrete DihedralEndpoints model/example certificate; the full examples and boundary checks remain in scope even when the classification uses another proved route.
/-- If [the unit complex translation parameter equals its inverse](hyp:hz), then
[every group element acts on the vectors (1, 1) and (1, -1) in the two-dimensional endpoint
model by the endpoint characters with that translation parameter and reflection signs plus one
and minus one, respectively](goal). -/
lemma dihedralEndpointModel_character_lines (z : Circle) (hz : z = z⁻¹)
    (g : infiniteDihedralGroup) :
    dihedralModelRepresentation z g ![1, 1] =
      (dihedralEndpointCharacter z 1 hz (by simp) g : ℂ) • ![1, 1] ∧
    dihedralModelRepresentation z g ![1, -1] =
      (dihedralEndpointCharacter z (-1) hz (by simp) g : ℂ) • ![1, -1] := by
  cases g <;> constructor <;>
    simp only [dihedralEndpointCharacter_r, dihedralEndpointCharacter_sr] <;>
    ext i <;> fin_cases i <;>
    simp [dihedralModelRepresentation, dihedralModelAction, dihedralEndpoint_zpow_neg z hz]

-- keep: Preserve dihedralEndpointModel_orthogonal as an independent law or endpoint of the draft's concrete DihedralEndpoints model/example certificate; the full examples and boundary checks remain in scope even when the classification uses another proved route.
/-- [The vectors (1, 1) and (1, -1) in complex Euclidean two-space have inner product zero](goal). -/
lemma dihedralEndpointModel_orthogonal :
    inner ℂ (WithLp.toLp 2 (![1, 1] : Fin 2 → ℂ))
      (WithLp.toLp 2 (![1, -1] : Fin 2 → ℂ)) = 0 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]

-- keep: Preserve dihedralEndpointIrreducible_distinct as an independent law or endpoint of the draft's concrete DihedralEndpoints model/example certificate; the full examples and boundary checks remain in scope even when the classification uses another proved route.
/-- If [a unit complex translation parameter equals its inverse](hyp:hz), then
[the endpoint representations with that translation parameter and reflection signs plus one
and minus one are not unitarily equivalent](goal). -/
lemma dihedralEndpointIrreducible_distinct (z : Circle) (hz : z = z⁻¹) :
    ¬GroupRepresentationUnitaryEquivalent infiniteDihedralGroup
      (dihedralEndpointIrreducible z 1 hz (by simp)).1
      (dihedralEndpointIrreducible z (-1) hz (by simp)).1 := by
  intro h
  have hb : (1 : Circle) = -1 :=
    ((dihedralEndpointIrreducible_equivalent_iff z 1 z (-1) hz (by simp) hz (by simp)).mp h).2
  have hc := congrArg (fun w : Circle ↦ (w : ℂ)) hb
  norm_num at hc

end Papers.PedersenFellMooreRanks
