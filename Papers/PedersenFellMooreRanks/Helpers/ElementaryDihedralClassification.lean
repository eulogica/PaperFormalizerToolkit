module

public import Papers.PedersenFellMooreRanks.Helpers.ElementaryDihedralEndpoints
public import Papers.PedersenFellMooreRanks.Helpers.ElementaryDihedralEquivalence
public import Papers.PedersenFellMooreRanks.Helpers.ElementaryDihedralMoore
public import Papers.PedersenFellMooreRanks.Helpers.UnitarySchur
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Complete irreducible models of the infinite dihedral group

A translation eigenvector with nonreal parameter generates the explicit two-dimensional
matrix model through v and the reflected vector. At a real parameter the translation
eigenspace is reflection invariant; a reflection eigenvector generates a sign character.
Concrete nonzero intertwiners and unitary Schur normalization identify the representations.
The Moore theorem supplies finite dimensionality for the final unconditional exhaustion;
the model-identification arguments themselves use only the standard foundations.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace Papers.PedersenFellMooreRanks
/-- If a continuous linear map between two unitary representations of the infinite dihedral
group [commutes with translation](hyp:ht) and [commutes with reflection](hyp:hr), then
[it commutes with the action of every group element on every vector](goal). -/
lemma dihedral_intertwines_of_generators
    (π σ : GroupUnitaryRepresentation infiniteDihedralGroup) (T : π.H →L[ℂ] σ.H)
    (ht : ∀ x, T (π.op dihedralTranslation x) = σ.op dihedralTranslation (T x))
    (hr : ∀ x, T (π.op dihedralReflection x) = σ.op dihedralReflection (T x)) :
    ∀ g x, T (π.op g x) = σ.op g (T x) := by
  have hiπ (g : infiniteDihedralGroup) (x : π.H) : π.op g (π.op g⁻¹ x) = x := by
    change (π.op g * π.op g⁻¹) x = x
    rw [← π.map_mul, mul_inv_cancel, π.map_one]
    rfl
  have hiσ (g : infiniteDihedralGroup) (x : σ.H) : σ.op g⁻¹ (σ.op g x) = x := by
    change (σ.op g⁻¹ * σ.op g) x = x
    rw [← σ.map_mul, inv_mul_cancel, σ.map_one]
    rfl
  let K : Subgroup (DihedralGroup 0) := {
    carrier := {g | ∀ x, T (π.op g x) = σ.op g (T x)}
    one_mem' := by intro x; rw [π.map_one, σ.map_one]; rfl
    mul_mem' := by
      intro a b ha hb x
      rw [π.map_mul, σ.map_mul]
      change T (π.op a (π.op b x)) = σ.op a (σ.op b (T x))
      rw [ha, hb]
    inv_mem' := by
      intro g hg x
      have he := hg (π.op g⁻¹ x)
      rw [hiπ] at he
      calc T (π.op g⁻¹ x) = σ.op g⁻¹ (σ.op g (T (π.op g⁻¹ x))) := (hiσ _ _).symm
           _ = σ.op g⁻¹ (T x) := congrArg (σ.op g⁻¹) he.symm }
  have htK : (DihedralGroup.r 1 : DihedralGroup 0) ∈ K := ht
  have hrK : (DihedralGroup.sr 0 : DihedralGroup 0) ∈ K := hr
  intro g
  change g ∈ K
  cases g with
  | r n =>
    obtain ⟨m, rfl⟩ := ZMod.intCast_surjective n
    have hm := K.zpow_mem htK m
    simpa only [DihedralGroup.r_one_zpow] using hm
  | sr n =>
    obtain ⟨m, rfl⟩ := ZMod.intCast_surjective n
    have hm := K.mul_mem hrK (K.zpow_mem htK m)
    simpa only [DihedralGroup.r_one_zpow, DihedralGroup.sr_mul_r, zero_add] using hm
end Papers.PedersenFellMooreRanks

namespace Papers.PedersenFellMooreRanks
/-- In any unitary representation of the infinite dihedral group,
[applying a group element and then its inverse returns the original vector](goal). -/
lemma dihedralUnitary_inv_apply (π : GroupUnitaryRepresentation infiniteDihedralGroup)
    (g : infiniteDihedralGroup) (v : π.H) : π.op g⁻¹ (π.op g v) = v := by
  change (π.op g⁻¹ * π.op g) v = v
  rw [← π.map_mul, inv_mul_cancel, π.map_one]
  rfl

/-- In the infinite dihedral group, [translation followed algebraically by reflection equals
reflection followed algebraically by inverse translation](goal). -/
lemma dihedral_translation_reflection_relation :
    dihedralTranslation * dihedralReflection = dihedralReflection * dihedralTranslation⁻¹ := by
  have h : (DihedralGroup.r (1 : ZMod 0)) * DihedralGroup.sr 0 =
      DihedralGroup.sr 0 * (DihedralGroup.r (1 : ZMod 0))⁻¹ := by simp
  exact h

/-- In the infinite dihedral group, [the square of reflection is the identity](goal). -/
lemma dihedral_reflection_square : dihedralReflection * dihedralReflection = 1 := by
  exact DihedralGroup.sr_mul_self (0 : ZMod 0)

/-- If [translation multiplies a vector by a unit complex number](hyp:hv), then
[inverse translation multiplies that vector by the inverse complex number](goal). -/
lemma dihedral_inverse_eigenvector (π : GroupUnitaryRepresentation infiniteDihedralGroup)
    (z : Circle) (v : π.H) (hv : π.op dihedralTranslation v = (z : ℂ) • v) :
    π.op dihedralTranslation⁻¹ v = ((z⁻¹ : Circle) : ℂ) • v := by
  have he := congrArg (π.op dihedralTranslation⁻¹) hv
  rw [dihedralUnitary_inv_apply, map_smul] at he
  calc
    _ = ((z : ℂ)⁻¹) • ((z : ℂ) • π.op dihedralTranslation⁻¹ v) :=
      (inv_smul_smul₀ z.coe_ne_zero _).symm
    _ = ((z : ℂ)⁻¹) • v := congrArg (fun x : π.H ↦ (z : ℂ)⁻¹ • x) he.symm

/-- If [translation multiplies a vector by a unit complex number](hyp:hv), then
[translation multiplies its reflected vector by the inverse complex number](goal). -/
lemma dihedral_reflected_eigenvector (π : GroupUnitaryRepresentation infiniteDihedralGroup)
    (z : Circle) (v : π.H) (hv : π.op dihedralTranslation v = (z : ℂ) • v) :
    π.op dihedralTranslation (π.op dihedralReflection v) =
      ((z⁻¹ : Circle) : ℂ) • π.op dihedralReflection v := by
  calc
    _ = π.op (dihedralTranslation * dihedralReflection) v :=
      congrArg (fun S : π.H →L[ℂ] π.H ↦ S v) (π.map_mul _ _).symm
    _ = π.op (dihedralReflection * dihedralTranslation⁻¹) v :=
      congrArg (fun g ↦ π.op g v) dihedral_translation_reflection_relation
    _ = π.op dihedralReflection (π.op dihedralTranslation⁻¹ v) :=
      congrArg (fun S : π.H →L[ℂ] π.H ↦ S v) (π.map_mul _ _)
    _ = _ := by rw [dihedral_inverse_eigenvector π z v hv, map_smul]

/-- For [a unitary representation of the infinite dihedral group](hyp:π) and
[a vector in its representation space](hyp:v), the [two-coordinate continuous linear map](goal)
sends a coordinate pair to the sum of its first coordinate times the vector and its second
coordinate times the reflected vector. -/
noncomputable def dihedralMatrixIntertwiner
    (π : GroupUnitaryRepresentation infiniteDihedralGroup) (v : π.H) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] π.H :=
  (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin 2 ↦ ℂ) 0).smulRight v +
    (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin 2 ↦ ℂ) 1).smulRight
      (π.op dihedralReflection v)

/-- [The two-coordinate map sends a coordinate pair to its first coordinate times the chosen
vector plus its second coordinate times the reflected vector](goal). -/
lemma dihedralMatrixIntertwiner_apply
    (π : GroupUnitaryRepresentation infiniteDihedralGroup) (v : π.H)
    (x : EuclideanSpace ℂ (Fin 2)) :
    dihedralMatrixIntertwiner π v x = x 0 • v + x 1 • π.op dihedralReflection v := rfl

/-- If [the chosen vector is nonzero](hyp:hv), then
[the two-coordinate map built from it and its reflection is nonzero](goal). -/
lemma dihedralMatrixIntertwiner_ne_zero
    (π : GroupUnitaryRepresentation infiniteDihedralGroup) (v : π.H) (hv : v ≠ 0) :
    dihedralMatrixIntertwiner π v ≠ 0 := by
  intro he
  have hz := congrArg (fun S : EuclideanSpace ℂ (Fin 2) →L[ℂ] π.H ↦
    S (WithLp.toLp 2 ![1, 0])) he
  have heval : dihedralMatrixIntertwiner π v (WithLp.toLp 2 ![1, 0]) = v := by
    rw [dihedralMatrixIntertwiner_apply]
    change (1 : ℂ) • v + (0 : ℂ) • π.op dihedralReflection v = v
    simp
  rw [heval, zero_apply] at hz
  exact hv hz

/-- If [a unit complex parameter differs from its inverse](hyp:hz) and
[translation multiplies a vector by that parameter](hyp:hv), then
[the two-coordinate map built from the vector commutes with every group action from the
corresponding two-dimensional irreducible model to the given representation](goal). -/
lemma dihedralMatrixIntertwiner_intertwines
    (π : GroupUnitaryRepresentation infiniteDihedralGroup) (z : Circle) (hz : z ≠ z⁻¹)
    (v : π.H) (hv : π.op dihedralTranslation v = (z : ℂ) • v) :
    ∀ g x, dihedralMatrixIntertwiner π v
      ((dihedralIrreducibleRepresentation z hz).1.op g x) =
        π.op g (dihedralMatrixIntertwiner π v x) := by
  have ht (x : EuclideanSpace ℂ (Fin 2)) :
      dihedralMatrixIntertwiner π v (dihedralHilbertModel z dihedralTranslation x) =
        π.op dihedralTranslation (dihedralMatrixIntertwiner π v x) := by
    rw [dihedralHilbertModel_translation]
    change (((z : ℂ) * x 0) • v + (((z⁻¹ : Circle) : ℂ) * x 1) •
      π.op dihedralReflection v) =
        π.op dihedralTranslation (x 0 • v + x 1 • π.op dihedralReflection v)
    rw [map_add, map_smul, map_smul, hv, dihedral_reflected_eigenvector π z v hv]
    simp only [smul_smul, mul_comm]
  have hr (x : EuclideanSpace ℂ (Fin 2)) :
      dihedralMatrixIntertwiner π v (dihedralHilbertModel z dihedralReflection x) =
        π.op dihedralReflection (dihedralMatrixIntertwiner π v x) := by
    rw [dihedralHilbertModel_reflection]
    change x 1 • v + x 0 • π.op dihedralReflection v =
      π.op dihedralReflection (x 0 • v + x 1 • π.op dihedralReflection v)
    rw [map_add, map_smul, map_smul]
    have hs : π.op dihedralReflection (π.op dihedralReflection v) = v := by
      change (π.op dihedralReflection * π.op dihedralReflection) v = v
      rw [← π.map_mul, dihedral_reflection_square, π.map_one]
      rfl
    rw [hs]
    exact add_comm _ _
  exact dihedral_intertwines_of_generators (dihedralIrreducibleRepresentation z hz).1 π
    (dihedralMatrixIntertwiner π v) ht hr

end Papers.PedersenFellMooreRanks

namespace Papers.PedersenFellMooreRanks
/-- In a finite-dimensional irreducible unitary representation of the infinite dihedral group,
[translation has a nonzero eigenvector with an eigenvalue on the unit circle](goal). -/
lemma dihedral_translation_eigenvector
    (π : GroupIrreducibleRepresentation infiniteDihedralGroup) [FiniteDimensional ℂ π.1.H] :
    ∃ (z : Circle) (v : π.1.H), v ≠ 0 ∧
      π.1.op dihedralTranslation v = (z : ℂ) • v := by
  have : Nontrivial π.1.H := π.2.1
  obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue (π.1.op dihedralTranslation).toLinearMap
  obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
  have he : π.1.op dihedralTranslation v = a • v := hv.apply_eq_smul
  have hn := ContinuousLinearMap.norm_map_of_mem_unitary
    (show π.1.op dihedralTranslation ∈ unitary (π.1.H →L[ℂ] π.1.H) from
      π.1.isUnitary dihedralTranslation) v
  rw [he, norm_smul] at hn
  have hna : ‖a‖ = 1 :=
    mul_right_cancel₀ (norm_ne_zero_iff.mpr hv.2) (hn.trans (one_mul ‖v‖).symm)
  let z : Circle := ⟨a, mem_sphere_zero_iff_norm.mpr hna⟩
  exact ⟨z, v, hv.2, he⟩

/-- In a finite-dimensional irreducible unitary representation, if
[a unit complex parameter differs from its inverse](hyp:hz), [a vector is nonzero](hyp:hvne),
and [translation multiplies that vector by the parameter](hyp:hv), then
[the representation is unitarily equivalent to the corresponding two-dimensional dihedral
model](goal). -/
lemma dihedral_equivalent_of_nonreal_eigenvector
    (π : GroupIrreducibleRepresentation infiniteDihedralGroup) [FiniteDimensional ℂ π.1.H]
    (z : Circle) (hz : z ≠ z⁻¹) (v : π.1.H) (hvne : v ≠ 0)
    (hv : π.1.op dihedralTranslation v = (z : ℂ) • v) :
    GroupRepresentationUnitaryEquivalent infiniteDihedralGroup
      (dihedralIrreducibleRepresentation z hz).1 π.1 := by
  have : FiniteDimensional ℂ (dihedralIrreducibleRepresentation z hz).1.H := by
    change FiniteDimensional ℂ (EuclideanSpace ℂ (Fin 2))
    infer_instance
  exact groupUnitaryEquivalent_of_nonzero_intertwiner _ _
    (dihedralIrreducibleRepresentation z hz).2 π.2 (dihedralMatrixIntertwiner π.1 v)
    (dihedralMatrixIntertwiner_ne_zero π.1 v hvne)
    (dihedralMatrixIntertwiner_intertwines π.1 z hz v hv)
end Papers.PedersenFellMooreRanks

namespace Papers.PedersenFellMooreRanks
/-- In a finite-dimensional irreducible unitary representation, suppose
[a unit complex parameter equals its inverse](hyp:hz), [a vector is nonzero](hyp:hvne), and
[translation multiplies that vector by the parameter](hyp:hv). Then
[there is a nonzero common eigenvector for translation and reflection, with the same translation
eigenvalue and a reflection eigenvalue on the unit circle equal to its own inverse](goal). -/
lemma dihedral_endpoint_joint_eigenvector
    (π : GroupIrreducibleRepresentation infiniteDihedralGroup) [FiniteDimensional ℂ π.1.H]
    (z : Circle) (hz : z = z⁻¹) (v : π.1.H) (hvne : v ≠ 0)
    (hv : π.1.op dihedralTranslation v = (z : ℂ) • v) :
    ∃ (e : Circle) (w : π.1.H), e = e⁻¹ ∧ w ≠ 0 ∧
      π.1.op dihedralTranslation w = (z : ℂ) • w ∧
      π.1.op dihedralReflection w = (e : ℂ) • w := by
  let E := Module.End.eigenspace (π.1.op dihedralTranslation).toLinearMap (z : ℂ)
  have hvE : v ∈ E := Module.End.mem_eigenspace_iff.mpr hv
  have hEne : E ≠ ⊥ := E.ne_bot_iff.mpr ⟨v, hvE, hvne⟩
  have : Nontrivial E := Submodule.nontrivial_iff_ne_bot.mpr hEne
  have hInv (x : π.1.H) (hx : x ∈ E) : π.1.op dihedralReflection x ∈ E := by
    apply Module.End.mem_eigenspace_iff.mpr
    change π.1.op dihedralTranslation (π.1.op dihedralReflection x) =
      (z : ℂ) • π.1.op dihedralReflection x
    have hx' : π.1.op dihedralTranslation x = (z : ℂ) • x :=
      Module.End.mem_eigenspace_iff.mp hx
    have he := dihedral_reflected_eigenvector π.1 z x hx'
    rw [← hz] at he
    exact he
  let R : E →ₗ[ℂ] E := {
    toFun := fun x ↦ ⟨π.1.op dihedralReflection x, hInv x x.2⟩
    map_add' x y := Subtype.ext (map_add (π.1.op dihedralReflection) (x : π.1.H) (y : π.1.H))
    map_smul' a x := Subtype.ext (map_smul (π.1.op dihedralReflection) a (x : π.1.H)) }
  obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue R
  obtain ⟨w, hw⟩ := ha.exists_hasEigenvector
  have hwne : (w : π.1.H) ≠ 0 := by
    intro he
    exact hw.2 (Subtype.ext he)
  have hwT : π.1.op dihedralTranslation (w : π.1.H) = (z : ℂ) • (w : π.1.H) :=
    Module.End.mem_eigenspace_iff.mp w.2
  have hwS : π.1.op dihedralReflection (w : π.1.H) = a • (w : π.1.H) :=
    congrArg Subtype.val hw.apply_eq_smul
  have hn := ContinuousLinearMap.norm_map_of_mem_unitary
    (show π.1.op dihedralReflection ∈ unitary (π.1.H →L[ℂ] π.1.H) from
      π.1.isUnitary dihedralReflection) (w : π.1.H)
  rw [hwS, norm_smul] at hn
  have hna : ‖a‖ = 1 :=
    mul_right_cancel₀ (norm_ne_zero_iff.mpr hwne) (hn.trans (one_mul ‖(w : π.1.H)‖).symm)
  let e : Circle := ⟨a, mem_sphere_zero_iff_norm.mpr hna⟩
  have hs : π.1.op dihedralReflection (π.1.op dihedralReflection (w : π.1.H)) =
      (w : π.1.H) := by
    change (π.1.op dihedralReflection * π.1.op dihedralReflection) (w : π.1.H) = _
    rw [← π.1.map_mul, dihedral_reflection_square, π.1.map_one]
    rfl
  rw [hwS, map_smul, hwS, smul_smul] at hs
  have ha2 : a * a = 1 := smul_left_injective ℂ hwne (hs.trans (one_smul ℂ (w : π.1.H)).symm)
  have he2 : e * e = 1 := Circle.coe_injective ha2
  have he : e = e⁻¹ := by
    calc e = e * (e * e⁻¹) := by rw [mul_inv_cancel, mul_one]
         _ = (e * e) * e⁻¹ := (mul_assoc _ _ _).symm
         _ = e⁻¹ := by rw [he2, one_mul]
  exact ⟨e, w, he, hwne, hwT, hwS⟩
end Papers.PedersenFellMooreRanks

namespace Papers.PedersenFellMooreRanks
/-- For [a unitary representation of the infinite dihedral group](hyp:π) and
[a vector in its representation space](hyp:v), the [continuous linear map from the complex
line](goal) sends each scalar to that scalar times the vector. -/
noncomputable def dihedralLineIntertwiner
    (π : GroupUnitaryRepresentation infiniteDihedralGroup) (v : π.H) : ℂ →L[ℂ] π.H :=
  (1 : ℂ →L[ℂ] ℂ).smulRight v

/-- [The map from the complex line associated with a vector sends each scalar to that scalar
times the vector](goal). -/
lemma dihedralLineIntertwiner_apply
    (π : GroupUnitaryRepresentation infiniteDihedralGroup) (v : π.H) (a : ℂ) :
    dihedralLineIntertwiner π v a = a • v := rfl

/-- If [the chosen vector is nonzero](hyp:hv), then
[its associated map from the complex line is nonzero](goal). -/
lemma dihedralLineIntertwiner_ne_zero
    (π : GroupUnitaryRepresentation infiniteDihedralGroup) (v : π.H) (hv : v ≠ 0) :
    dihedralLineIntertwiner π v ≠ 0 := by
  intro he
  have hz := congrArg (fun S : ℂ →L[ℂ] π.H ↦ S 1) he
  rw [dihedralLineIntertwiner_apply, one_smul, zero_apply] at hz
  exact hv hz

/-- If [the translation parameter equals its inverse](hyp:hz) and
[the reflection parameter equals its inverse](hyp:he), and a vector
[has the first parameter as its translation eigenvalue](hyp:htv) and
[the second as its reflection eigenvalue](hyp:hrv), then
[its scalar-multiplication map commutes with every group action from the corresponding
one-dimensional endpoint model to the given representation](goal). -/
lemma dihedralLineIntertwiner_intertwines
    (π : GroupUnitaryRepresentation infiniteDihedralGroup) (z e : Circle)
    (hz : z = z⁻¹) (he : e = e⁻¹) (v : π.H)
    (htv : π.op dihedralTranslation v = (z : ℂ) • v)
    (hrv : π.op dihedralReflection v = (e : ℂ) • v) :
    ∀ g a, dihedralLineIntertwiner π v
      ((dihedralEndpointIrreducible z e hz he).1.op g a) =
        π.op g (dihedralLineIntertwiner π v a) := by
  have ht (a : ℂ) :
      dihedralLineIntertwiner π v ((dihedralEndpointIrreducible z e hz he).1.op
        dihedralTranslation a) = π.op dihedralTranslation (dihedralLineIntertwiner π v a) := by
    rw [dihedralEndpointIrreducible_op, dihedralEndpointCharacter_translation]
    change ((z : ℂ) * a) • v = π.op dihedralTranslation (a • v)
    rw [map_smul, htv, smul_smul, mul_comm]
  have hr (a : ℂ) :
      dihedralLineIntertwiner π v ((dihedralEndpointIrreducible z e hz he).1.op
        dihedralReflection a) = π.op dihedralReflection (dihedralLineIntertwiner π v a) := by
    rw [dihedralEndpointIrreducible_op, dihedralEndpointCharacter_reflection]
    change ((e : ℂ) * a) • v = π.op dihedralReflection (a • v)
    rw [map_smul, hrv, smul_smul, mul_comm]
  exact dihedral_intertwines_of_generators (dihedralEndpointIrreducible z e hz he).1 π
    (dihedralLineIntertwiner π v) ht hr

/-- In a finite-dimensional irreducible unitary representation, suppose
[the translation parameter equals its inverse](hyp:hz),
[the reflection parameter equals its inverse](hyp:he), and [a vector is nonzero](hyp:hvne),
[has the first parameter as its translation eigenvalue](hyp:htv), and
[has the second as its reflection eigenvalue](hyp:hrv). Then
[the representation is unitarily equivalent to the corresponding one-dimensional endpoint
model](goal). -/
lemma dihedral_equivalent_of_joint_eigenvector
    (π : GroupIrreducibleRepresentation infiniteDihedralGroup) [FiniteDimensional ℂ π.1.H]
    (z e : Circle) (hz : z = z⁻¹) (he : e = e⁻¹) (v : π.1.H) (hvne : v ≠ 0)
    (htv : π.1.op dihedralTranslation v = (z : ℂ) • v)
    (hrv : π.1.op dihedralReflection v = (e : ℂ) • v) :
    GroupRepresentationUnitaryEquivalent infiniteDihedralGroup
      (dihedralEndpointIrreducible z e hz he).1 π.1 := by
  have : FiniteDimensional ℂ (dihedralEndpointIrreducible z e hz he).1.H := by
    change FiniteDimensional ℂ ℂ
    infer_instance
  exact groupUnitaryEquivalent_of_nonzero_intertwiner _ _
    (dihedralEndpointIrreducible z e hz he).2 π.2 (dihedralLineIntertwiner π.1 v)
    (dihedralLineIntertwiner_ne_zero π.1 v hvne)
    (dihedralLineIntertwiner_intertwines π.1 z e hz he v htv hrv)

-- keep: Preserve dihedral_irreducible_circle_models as an independent law or endpoint of the draft's concrete DihedralClassification model/example certificate; the full examples and boundary checks remain in scope even when the classification uses another proved route.
/-- [Every irreducible unitary representation of the infinite dihedral group is unitarily
equivalent either to a two-dimensional model with a unit complex parameter different from its
inverse, or to a one-dimensional endpoint model whose two parameters equal their inverses](goal). -/
theorem dihedral_irreducible_circle_models
    (π : GroupIrreducibleRepresentation infiniteDihedralGroup) :
    (∃ (z : Circle) (hz : z ≠ z⁻¹), GroupRepresentationUnitaryEquivalent infiniteDihedralGroup
      (dihedralIrreducibleRepresentation z hz).1 π.1) ∨
    (∃ (z e : Circle) (hz : z = z⁻¹) (he : e = e⁻¹),
      GroupRepresentationUnitaryEquivalent infiniteDihedralGroup
        (dihedralEndpointIrreducible z e hz he).1 π.1) := by
  have : FiniteDimensional ℂ π.1.H := infiniteDihedral_isMoore π
  obtain ⟨z, v, hvne, hv⟩ := dihedral_translation_eigenvector π
  by_cases hz : z = z⁻¹
  · obtain ⟨e, w, he, hwne, hwT, hwS⟩ :=
      dihedral_endpoint_joint_eigenvector π z hz v hvne hv
    exact Or.inr ⟨z, e, hz, he, dihedral_equivalent_of_joint_eigenvector π z e hz he w hwne
      hwT hwS⟩
  · exact Or.inl ⟨z, hz, dihedral_equivalent_of_nonreal_eigenvector π z hz v hvne hv⟩
end Papers.PedersenFellMooreRanks

namespace Papers.PedersenFellMooreRanks
/-- If [a unit complex number differs from its inverse](hyp:hz), then
[there is an angle strictly between zero and pi whose complex exponential is that number or
its inverse](goal). -/
lemma dihedral_nonreal_angle_data (z : Circle) (hz : z ≠ z⁻¹) :
    ∃ (u : ℝ) (_hu : 0 < u) (_huπ : u < Real.pi),
      Circle.exp u = z ∨ Circle.exp u = z⁻¹ := by
  have hπ : Circle.exp Real.pi = -1 := by
    apply Circle.coe_injective
    rw [Circle.coe_exp, Complex.exp_pi_mul_I]
    rfl
  have ha0 : Complex.arg (z : ℂ) ≠ 0 := by
    intro he
    have hz1 : z = 1 := Circle.arg_eq_zero.mp he
    apply hz
    rw [hz1]
    simp
  have haπ : Complex.arg (z : ℂ) ≠ Real.pi := by
    intro he
    have hze : z = Circle.exp Real.pi :=
      (Circle.exp_arg z).symm.trans (congrArg Circle.exp he)
    apply hz
    rw [hze, hπ]
    simp
  have halt : Complex.arg (z : ℂ) < Real.pi := by
    have hle := Complex.arg_le_pi (z : ℂ)
    exact lt_of_le_of_ne hle haπ
  by_cases hpos : 0 < Complex.arg (z : ℂ)
  · exact ⟨Complex.arg (z : ℂ), hpos, halt, Or.inl (Circle.exp_arg z)⟩
  · have hneg : Complex.arg (z : ℂ) < 0 := by
      exact lt_of_le_of_ne (le_of_not_gt hpos) ha0
    refine ⟨-Complex.arg (z : ℂ), by linarith, ?_, Or.inr ?_⟩
    · linarith [Complex.neg_pi_lt_arg (z : ℂ)]
    · rw [Circle.exp_neg, Circle.exp_arg]

/-- [Every irreducible unitary representation of the infinite dihedral group is unitarily
equivalent either to a two-dimensional model at an angle strictly between zero and pi, or to a
one-dimensional endpoint model with translation and reflection signs independently equal to
plus or minus one](goal). -/
theorem dihedral_irreducible_models
    (π : GroupIrreducibleRepresentation infiniteDihedralGroup) :
    (∃ (u : ℝ) (hu : 0 < u) (huπ : u < Real.pi),
      GroupRepresentationUnitaryEquivalent infiniteDihedralGroup
        (dihedralInteriorIrreducible u hu huπ).1 π.1) ∨
    (∃ (z e : Circle), (z = 1 ∨ z = -1) ∧ (e = 1 ∨ e = -1) ∧
      ∃ (hz : z = z⁻¹) (he : e = e⁻¹),
        GroupRepresentationUnitaryEquivalent infiniteDihedralGroup
          (dihedralEndpointIrreducible z e hz he).1 π.1) := by
  have : FiniteDimensional ℂ π.1.H := infiniteDihedral_isMoore π
  obtain ⟨z, v, hvne, hv⟩ := dihedral_translation_eigenvector π
  by_cases hz : z = z⁻¹
  · obtain ⟨e, w, he, hwne, hwT, hwS⟩ :=
      dihedral_endpoint_joint_eigenvector π z hz v hvne hv
    exact Or.inr ⟨z, e, (dihedralEndpoint_parameter_iff z).mp hz,
      (dihedralEndpoint_parameter_iff e).mp he, hz, he,
      dihedral_equivalent_of_joint_eigenvector π z e hz he w hwne hwT hwS⟩
  · obtain ⟨u, hu, huπ, heq | heq⟩ := dihedral_nonreal_angle_data z hz
    · have hv' : π.1.op dihedralTranslation v = (Circle.exp u : ℂ) • v := by
        rw [heq]
        exact hv
      exact Or.inl ⟨u, hu, huπ, dihedral_equivalent_of_nonreal_eigenvector π (Circle.exp u)
        (dihedralAngle_parameter_ne_inv u hu huπ) v hvne hv'⟩
    · have hwne : π.1.op dihedralReflection v ≠ 0 := by
        intro he
        have hs : π.1.op dihedralReflection (π.1.op dihedralReflection v) = v := by
          change (π.1.op dihedralReflection * π.1.op dihedralReflection) v = v
          rw [← π.1.map_mul, dihedral_reflection_square, π.1.map_one]
          rfl
        rw [he, map_zero] at hs
        exact hvne hs.symm
      have hw : π.1.op dihedralTranslation (π.1.op dihedralReflection v) =
          (Circle.exp u : ℂ) • π.1.op dihedralReflection v := by
        rw [heq]
        exact dihedral_reflected_eigenvector π.1 z v hv
      exact Or.inl ⟨u, hu, huπ, dihedral_equivalent_of_nonreal_eigenvector π (Circle.exp u)
        (dihedralAngle_parameter_ne_inv u hu huπ) (π.1.op dihedralReflection v) hwne hw⟩
end Papers.PedersenFellMooreRanks
