module

public import Papers.DixmierSpectra260926319v2.Certificate.FockSectorUnitaryClassification
public import Papers.DixmierSpectra260926319v2.Certificate.FockSectorCompressionCodeMap
public import Papers.DixmierSpectra260926319v2.Certificate.FockGNSCodeEquivalence
public import Papers.DixmierSpectra260926319v2.Certificate.BorelGNSCodeEquivalence
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Toolkit.Foundations.Operator.WordToeplitzAlgebraAt

/-!
# Reinduction from the Borel compression code

On each dimension stratum, induction of the fixed-model vacuum
compression recovers the representation up to unitary equivalence.
The gluing construction gives the same result for its Borel code.
-/

@[expose] public section

noncomputable section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Toolkit.Foundations.Operator
open CollapseS2FixedDimensionRepresentationSpace FockCoefficientSOT
open scoped CStarAlgebra

universe u

variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

local notation "L" => GNSModel ℕ
local instance : Nontrivial L := gnsPositiveDimensionModel_nontrivial none

variable (ρ : A →⋆ₐ[ℂ] (GNSModel ℕ →L[ℂ] GNSModel ℕ)) (hρ : Function.Injective ρ)

local notation "D" => WordToeplitzAlgebraAt (I := ℕ) (A := A) Unit (wordToeplitzCorrespondence ρ hρ)
local notation "Sector" => FockIrreducibleVacuumSector ρ hρ (H := L)

variable (v : ℕ → L) (hv : DenseRange v)

set_option maxHeartbeats 1600000 in
/-- Induction of the fixed-model compression at a given dimension recovers the representation. -/
theorem fockSector_induced_compressionAtDimension_unitary (d : Option ℕ)
    (s : fockSectorPositiveCompressionStratum ρ hρ v d) :
    ∃ U : WordHilbertSum ℕ (GNSModel (GNSPositiveDimensionIndex d)) ≃ₗᵢ[ℂ] L,
      ∀ (a : D) z, U (wordToeplitzInduced ρ hρ
        (LinearIsometryEquiv.refl ℂ (GNSModel (GNSPositiveDimensionIndex d)))
        (fockSectorCompressionCodeAtDimension ρ hρ v hv d s).val a z) = s.val.val a (U z) := by
  cases d with
  | none =>
    let t : nonzeroGramRowInfiniteDomain (fockSectorResidualTest ρ hρ v) := ⟨s.val.val, s.property⟩
    exact fockSector_induced_fixedCompression_unitary ρ hρ s.val.val s.val.property.1
      s.val.property.2 v hv (fockSectorInfiniteRankEquiv ρ hρ v t)
  | some n =>
    let t : nonzeroGramRowFiniteDomain (fockSectorResidualTest ρ hρ v) (n + 1) :=
      ⟨s.val.val, s.property⟩
    exact fockSector_induced_fixedCompression_unitary ρ hρ s.val.val s.val.property.1
      s.val.property.2 v hv (fockSectorFiniteRankEquiv ρ hρ v t)

/-- The isometry onto the fixed carrier intertwines the induced representation with the induced
code. -/
theorem fockGNSCodeAtDimension_intertwines (d : Option ℕ) (π : GNSIrreducibleCode A d) (a : D)
    (z : WordHilbertSum ℕ (GNSModel (GNSPositiveDimensionIndex d))) :
    fockGNSOutputEquiv d (wordToeplitzInduced ρ hρ
      (LinearIsometryEquiv.refl ℂ (GNSModel (GNSPositiveDimensionIndex d))) π.val a z) =
        (fockGNSCodeAtDimension ρ hρ d π).val a (fockGNSOutputEquiv d z) :=
  transportRepresentation_intertwines _ _ a z

/-- Induction from the fixed-model compression at a given dimension recovers the representation on
the fixed carrier. -/
theorem fockGNSCodeAtDimension_compression_unitary (d : Option ℕ)
    (s : fockSectorPositiveCompressionStratum ρ hρ v d) :
    ∃ U : L ≃ₗᵢ[ℂ] L, ∀ (a : D) z, U ((fockGNSCodeAtDimension ρ hρ d
      (fockSectorCompressionCodeAtDimension ρ hρ v hv d s)).val a z) = s.val.val a (U z) :=
  exists_unitary_of_intertwiners ⟨fockGNSOutputEquiv d, fockGNSCodeAtDimension_intertwines ρ hρ d _⟩
    (fockSector_induced_compressionAtDimension_unitary ρ hρ v hv d s)

omit [PartialOrder A] [StarOrderedRing A] in
/-- Unitary equivalence of two codes of given dimensions, written out. -/
theorem gnsCodeUnitaryEquivalent_mk_iff {d d' : Option ℕ} (π : GNSIrreducibleCode A d)
    (σ : GNSIrreducibleCode A d') :
    GNSCodeUnitaryEquivalent (⟨d, π⟩ : GNSIrreducibleCodeSum A) ⟨d', σ⟩ ↔
      ∃ U : GNSModel (GNSPositiveDimensionIndex d) ≃ₗᵢ[ℂ] GNSModel (GNSPositiveDimensionIndex d'),
        ∀ (b : A) x, U (π.val b x) = σ.val b (U x) :=
  Iff.rfl

set_option maxHeartbeats 3200000 in
/-- Reinduction gives a unitarily equivalent code on the fixed infinite output carrier. -/
theorem fockGNSInduction_compressionCodeMap_equivalent (s : Sector) :
    GNSCodeUnitaryEquivalent
      (fockGNSCodeInduction ρ hρ (fockSectorCompressionCodeMap ρ hρ v hv s))
      (⟨none, ⟨s.val, s.property.1⟩⟩ : GNSIrreducibleCodeSum D) := by
  have hSite : s ∈ ⋃ d, fockSectorPositiveCompressionStratum ρ hρ v d := by
    rw [fockSectorPositiveCompressionStratum_cover ρ hρ v hv]
    trivial
  obtain ⟨d, hd⟩ := Set.mem_iUnion.mp hSite
  have hCode : fockSectorCompressionCodeMap ρ hρ v hv s =
      (⟨d, fockSectorCompressionCodeAtDimension ρ hρ v hv d ⟨s, hd⟩⟩ : GNSIrreducibleCodeSum A) :=
    Set.liftCover_of_mem hd
  rw [hCode]
  exact (gnsCodeUnitaryEquivalent_mk_iff (A := D) _ _).2
    (fockGNSCodeAtDimension_compression_unitary ρ hρ v hv d ⟨s, hd⟩)

/-- Every induced code on the output carrier has nonzero vacuum. -/
theorem fockGNSCodeInduction_vacuum_ne_bot (π : GNSIrreducibleCodeSum A) :
    orthogonalIsometryVacuum
      (wordToeplitzRepresentationLetter ρ hρ (fockGNSCodeAtDimension ρ hρ π.1 π.2).val) ≠ ⊥ := by
  let e := LinearIsometryEquiv.refl ℂ (GNSModel (GNSPositiveDimensionIndex π.1))
  let P := wordToeplitzInduced ρ hρ e π.2.val
  let E := fockGNSOutputEquiv π.1
  have hP := fockSector_vacuum_ne_bot_of_induced ρ hρ e π.2.val
  exact (fockSector_vacuum_ne_bot_iff_of_unitaryIntertwiner ρ hρ P
    (transportRepresentation E P) E (transportRepresentation_intertwines E P)).1 hP

/-- Unitary equivalence with an induced code, written out on the fixed carrier. -/
theorem fockGNSCodeInduction_unitaryEquivalent_mk_iff (π : GNSIrreducibleCodeSum A)
    (τ : GNSIrreducibleCode D none) :
    GNSCodeUnitaryEquivalent (fockGNSCodeInduction ρ hρ π) (⟨none, τ⟩ : GNSIrreducibleCodeSum D) ↔
      ∃ U : L ≃ₗᵢ[ℂ] L, ∀ (a : D) z,
        U ((fockGNSCodeAtDimension ρ hρ π.1 π.2).val a z) = τ.val a (U z) :=
  gnsCodeUnitaryEquivalent_mk_iff (A := D) (fockGNSCodeAtDimension ρ hρ π.1 π.2) τ

/-- A code which is equivalent to an induced code has nonzero vacuum. -/
theorem fockGNSCode_vacuum_ne_bot_of_equivalent (π : GNSIrreducibleCodeSum A)
    (τ : GNSIrreducibleCode D none)
    (h : ∃ U : L ≃ₗᵢ[ℂ] L, ∀ (a : D) z,
      U ((fockGNSCodeAtDimension ρ hρ π.1 π.2).val a z) = τ.val a (U z)) :
    orthogonalIsometryVacuum (wordToeplitzRepresentationLetter ρ hρ τ.val) ≠ ⊥ := by
  obtain ⟨U, hU⟩ := h
  exact (fockSector_vacuum_ne_bot_iff_of_unitaryIntertwiner ρ hρ
    (fockGNSCodeAtDimension ρ hρ π.1 π.2).val τ.val U hU).1
    (fockGNSCodeInduction_vacuum_ne_bot ρ hρ π)

set_option maxHeartbeats 3200000 in
include hv in
/-- The codes with nonzero vacuum are, up to unitary equivalence, the induced codes. -/
theorem fockGNSCode_nonzeroVacuum_iff_induced_up_to_equiv (τ : GNSIrreducibleCode D none) :
    orthogonalIsometryVacuum (wordToeplitzRepresentationLetter ρ hρ τ.val) ≠ ⊥ ↔
      ∃ π, GNSCodeUnitaryEquivalent (fockGNSCodeInduction ρ hρ π)
        (⟨none, τ⟩ : GNSIrreducibleCodeSum D) :=
  ⟨fun h ↦ ⟨fockSectorCompressionCodeMap ρ hρ v hv ⟨τ.val, τ.property, h⟩,
    fockGNSInduction_compressionCodeMap_equivalent ρ hρ v hv ⟨τ.val, τ.property, h⟩⟩,
    fun ⟨π, hπ⟩ ↦ fockGNSCode_vacuum_ne_bot_of_equivalent ρ hρ π τ
      ((fockGNSCodeInduction_unitaryEquivalent_mk_iff ρ hρ π τ).1 hπ)⟩

set_option maxHeartbeats 3200000 in
/-- If a code is equivalent to the code induced from π, then its compression is equivalent to
π. -/
theorem fockGNSCodeCompression_recovers_inducing_class (s : Sector)
    (π : GNSIrreducibleCodeSum A)
    (h : GNSCodeUnitaryEquivalent (⟨none, ⟨s.val, s.property.1⟩⟩ : GNSIrreducibleCodeSum D)
      (fockGNSCodeInduction ρ hρ π)) :
    GNSCodeUnitaryEquivalent (fockSectorCompressionCodeMap ρ hρ v hv s) π := by
  apply (fockGNSCodeInduction_unitaryEquivalent_iff ρ hρ _ _).1
  exact (gnsCodeUnitaryEquivalent_equivalence (A := D)).trans
    (fockGNSInduction_compressionCodeMap_equivalent ρ hρ v hv s) h

/-- The countably many orthogonal letter ranges force the ambient representation space to be
infinite dimensional. -/
theorem fockSector_not_finiteDimensional
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H] (σ : RepOn D H) : ¬FiniteDimensional ℂ H := by
  intro hf
  let _ : FiniteDimensional ℂ H := hf
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  let S := wordToeplitzRepresentationLetter ρ hρ σ
  have hn (i : ℕ) : S i x ≠ 0 := by
    intro h
    have hh : (S i).adjoint (S i x) = x := by
      simpa only [mul_apply_eq_comp, one_apply_eq_self] using
        DFunLike.congr_fun (fockSector_letter_isometry ρ hρ σ i) x
    rw [h, map_zero] at hh
    exact hx hh.symm
  have ho : Pairwise fun i j : ℕ => inner ℂ (S i x) (S j x) = 0 := by
    intro i j hij
    have hS := fockSector_letters_orthogonal (H := H) ρ hρ σ
    rw [← ContinuousLinearMap.adjoint_inner_right,
      orthogonalIsometry_adjoint_apply_other S hS hij, inner_zero_right]
  exact Module.Finite.not_linearIndependent_of_infinite (fun i : ℕ => S i x)
    (linearIndependent_of_ne_zero_of_inner_eq_zero hn ho)

/-- There is no irreducible representation of finite dimension. -/
theorem fockGNSCode_no_finite_summand (d : ℕ) (σ : GNSIrreducibleCode D (some d)) : False := by
  let C := GNSModel (Fin (d + 1))
  let _ : Nontrivial C := gnsPositiveDimensionModel_nontrivial (some d)
  let f : C →ₗ[ℂ] (Fin (d + 1) → ℂ) :=
    { toFun := fun x ↦ (x : Fin (d + 1) → ℂ)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hf : Function.Injective f := Subtype.coe_injective
  exact fockSector_not_finiteDimensional ρ hρ σ.val (FiniteDimensional.of_injective f hf)

#print axioms fockGNSCode_no_finite_summand
#print axioms fockGNSInduction_compressionCodeMap_equivalent
#print axioms fockGNSCode_nonzeroVacuum_iff_induced_up_to_equiv
#print axioms fockGNSCodeCompression_recovers_inducing_class

end Papers.DixmierSpectra260926319v2.Certificate
