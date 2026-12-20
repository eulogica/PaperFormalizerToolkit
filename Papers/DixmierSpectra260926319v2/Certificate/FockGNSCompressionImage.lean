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

/-- Reinduction gives a unitarily equivalent code on the fixed infinite output carrier. -/
theorem fockGNSInduction_compressionCodeMap_equivalent (s : Sector) :
    GNSCodeUnitaryEquivalent
      (fockGNSCodeInduction ρ hρ (fockSectorCompressionCodeMap ρ hρ v hv s))
      (⟨none, ⟨s.val, s.property.1⟩⟩ : GNSIrreducibleCodeSum D) := by
  have hCover := fockSectorPositiveCompressionStratum_cover ρ hρ v hv
  have hSite : s ∈ ⋃ d, fockSectorPositiveCompressionStratum ρ hρ v d := by
    rw [hCover]
    trivial
  obtain ⟨d, hd⟩ := Set.mem_iUnion.mp hSite
  let c := fockSectorCompressionCodeAtDimension ρ hρ v hv d ⟨s, hd⟩
  have hCode : fockSectorCompressionCodeMap ρ hρ v hv s =
      (⟨d, c⟩ : GNSIrreducibleCodeSum A) :=
    Set.liftCover_of_mem hd
  let e := LinearIsometryEquiv.refl ℂ (GNSModel (GNSPositiveDimensionIndex d))
  let P := wordToeplitzInduced ρ hρ e c.val
  let E := fockGNSOutputEquiv d
  have hWord : ∃ U : WordHilbertSum ℕ (GNSModel (GNSPositiveDimensionIndex d)) ≃ₗᵢ[ℂ] L,
      ∀ (a : D) z, U (P a z) = s.val a (U z) := by
    dsimp only [P, e, c]
    cases d with
    | none =>
      let t : nonzeroGramRowInfiniteDomain (fockSectorResidualTest ρ hρ v) := ⟨s.val, hd⟩
      exact fockSector_induced_fixedCompression_unitary ρ hρ s.val s.property.1 s.property.2
        v hv (fockSectorInfiniteRankEquiv ρ hρ v t)
    | some n =>
      let t : nonzeroGramRowFiniteDomain (fockSectorResidualTest ρ hρ v) (n + 1) := ⟨s.val, hd⟩
      exact fockSector_induced_fixedCompression_unitary ρ hρ s.val s.property.1 s.property.2
        v hv (fockSectorFiniteRankEquiv ρ hρ v t)
  rw [hCode]
  change ∃ W : L ≃ₗᵢ[ℂ] L, ∀ (a : D) y,
    W (transportRepresentation E P a y) = s.val a (W y)
  obtain ⟨U, hU⟩ := hWord
  refine ⟨E.symm.trans U, ?_⟩
  intro a y
  have he : E.symm (transportRepresentation E P a y) = P a (E.symm y) := by
    apply E.injective
    rw [E.apply_symm_apply, transportRepresentation_intertwines, E.apply_symm_apply]
  change U (E.symm (transportRepresentation E P a y)) = s.val a (U (E.symm y))
  rw [he, hU]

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

include hv in
theorem fockGNSCode_nonzeroVacuum_iff_induced_up_to_equiv (τ : GNSIrreducibleCode D none) :
    orthogonalIsometryVacuum (wordToeplitzRepresentationLetter ρ hρ τ.val) ≠ ⊥ ↔
      ∃ π, GNSCodeUnitaryEquivalent (fockGNSCodeInduction ρ hρ π)
        (⟨none, τ⟩ : GNSIrreducibleCodeSum D) := by
  constructor
  · intro h
    let s : Sector := ⟨τ.val, τ.property, h⟩
    exact ⟨fockSectorCompressionCodeMap ρ hρ v hv s,
      fockGNSInduction_compressionCodeMap_equivalent ρ hρ v hv s⟩
  · rintro ⟨π, U, hU⟩
    exact (fockSector_vacuum_ne_bot_iff_of_unitaryIntertwiner ρ hρ
      (fockGNSCodeAtDimension ρ hρ π.1 π.2).val τ.val U hU).1
      (fockGNSCodeInduction_vacuum_ne_bot ρ hρ π)

theorem fockGNSCodeCompression_recovers_inducing_class (s : Sector)
    (π : GNSIrreducibleCodeSum A)
    (h : GNSCodeUnitaryEquivalent (⟨none, ⟨s.val, s.property.1⟩⟩ : GNSIrreducibleCodeSum D)
      (fockGNSCodeInduction ρ hρ π)) :
    GNSCodeUnitaryEquivalent (fockSectorCompressionCodeMap ρ hρ v hv s) π := by
  apply (fockGNSCodeInduction_unitaryEquivalent_iff ρ hρ _ _).1
  exact (gnsCodeUnitaryEquivalent_equivalence (A := D)).trans
    (fockGNSInduction_compressionCodeMap_equivalent ρ hρ v hv s) h
/-- The countably many orthogonal letter ranges force the ambient representation space to be infinite dimensional. -/
theorem fockSector_not_finiteDimensional
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H] (σ : RepOn D H) : ¬FiniteDimensional ℂ H := by
  intro hf
  letI : FiniteDimensional ℂ H := hf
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
    rw [← ContinuousLinearMap.adjoint_inner_right,
      orthogonalIsometry_adjoint_apply_other S (fockSector_letters_orthogonal ρ hρ σ) hij,
      inner_zero_right]
  exact Module.Finite.not_linearIndependent_of_infinite (fun i : ℕ => S i x)
    (linearIndependent_of_ne_zero_of_inner_eq_zero hn ho)

theorem fockGNSCode_no_finite_summand (d : ℕ) (σ : GNSIrreducibleCode D (some d)) : False := by
  let C := GNSModel (Fin (d + 1))
  letI : Nontrivial C := gnsPositiveDimensionModel_nontrivial (some d)
  let f : C →ₗ[ℂ] (Fin (d + 1) → ℂ) where
    toFun x := (x : Fin (d + 1) → ℂ)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
  have hf : Function.Injective f := Subtype.coe_injective
  exact fockSector_not_finiteDimensional ρ hρ σ.val (FiniteDimensional.of_injective f hf)
#print axioms fockGNSCode_no_finite_summand
#print axioms fockGNSInduction_compressionCodeMap_equivalent
#print axioms fockGNSCode_nonzeroVacuum_iff_induced_up_to_equiv
#print axioms fockGNSCodeCompression_recovers_inducing_class

end Papers.DixmierSpectra260926319v2.Certificate