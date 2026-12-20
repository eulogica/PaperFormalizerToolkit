module

public import Papers.DixmierSpectra260926319v2.Certificate.FockSectorWordRange
public import Papers.DixmierSpectra260926319v2.Certificate.FockGNSCodeInduction
public import Toolkit.Foundations.Operator.DenseStarGeneratorIntertwiner
public import Toolkit.Foundations.Operator.OrthogonalIsometryVacuumCoefficientRep
public import Toolkit.Foundations.Operator.OrthogonalIsometryWordCoefficientIntertwiner
public import Toolkit.Foundations.Operator.WordToeplitzVacuumSeparation
public import Toolkit.Foundations.Operator.WordToeplitzAlgebraAt

/-!
# Identification of a representation from its vacuum

The joint kernel carries the restricted coefficient representation.
The word isometry intertwines the induced representation with the
original representation. On the irreducible nonzero-vacuum sector,
the word isometry is onto.
-/

@[expose] public section

noncomputable section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Toolkit.Foundations.Operator
open CollapseS2FixedDimensionRepresentationSpace CollapseS2IrreducibleRepresentationGDelta
open scoped CStarAlgebra

universe u w j

variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] {J : Type j}

local notation "L" => HilbertSumL2 ℕ ℂ

variable (ρ : A →⋆ₐ[ℂ] (L →L[ℂ] L)) (hρ : Function.Injective ρ)

local notation "X" => wordToeplitzCorrespondence ρ hρ
local notation "D" => WordToeplitzAlgebraAt (I := ℕ) (A := A) H X

variable (σ : RepOn D H)

local notation "S" => wordToeplitzRepresentationLetter ρ hρ σ
local notation "B" => wordToeplitzRepresentationCoefficient ρ hρ σ
local notation "V" => orthogonalIsometryVacuum S
local notation "W" => WordHilbertSum ℕ V

def fockSectorVacuumRepresentation : A →⋆ₐ[ℂ] (V →L[ℂ] V) :=
  orthogonalIsometryVacuumCoefficientRep S B
    (fun a i j => ρ a (lp.single 2 i (1 : ℂ)) j)
    (hasSum_wordToeplitzRepresentation_letter_covariance ρ hρ σ)

theorem fockSectorVacuumRepresentation_coe_apply (a : A) (x : V) :
    ((fockSectorVacuumRepresentation ρ hρ σ a x : V) : H) = B a (x : H) :=
  rfl

variable (e : V ≃ₗᵢ[ℂ] HilbertSumL2 J ℂ)

local notation "U" => fockSectorWordIsometry ρ hρ σ
local notation "π" => fockSectorVacuumRepresentation ρ hρ σ
local notation "P" => wordToeplitzInduced ρ hρ e π

theorem fockSectorWordIsometry_intertwines (a : D) (v : W) :
    U (P a v) = σ a (U v) := by
  have hcoeff (b : A) (x : W) :
      U (P (toeplitzCoefficientGenerator X b) x) =
        σ (toeplitzCoefficientGenerator X b) (U x) := by
    rw [wordToeplitzInduced_coefficient]
    exact orthogonalIsometryWordVacuumIsometry_intertwines_coefficient S B
      (fockSector_letter_isometry ρ hρ σ) (fockSector_letters_orthogonal ρ hρ σ)
      ρ (hasSum_wordToeplitzRepresentation_letter_covariance ρ hρ σ)
      e π (fockSectorVacuumRepresentation_coe_apply ρ hρ σ) b x
  refine intertwines_of_dense_starGenerators P σ U.toContinuousLinearMap
    (dense_adjoin_wordToeplitzLetterGenerators ρ hρ) ?_ ?_ a v
  · intro g hg x
    rcases hg with ⟨b, rfl⟩ | ⟨i, rfl⟩
    · exact hcoeff b x
    · rw [wordToeplitzInduced_creation_single]
      exact orthogonalIsometryWordVacuumIsometry_intertwines_creation S
        (fockSector_letter_isometry ρ hρ σ) (fockSector_letters_orthogonal ρ hρ σ) i x
  · intro g hg x
    rcases hg with ⟨b, rfl⟩ | ⟨i, rfl⟩
    · have h : star (toeplitzCoefficientGenerator X b : D) =
          toeplitzCoefficientGenerator X (star b) :=
        (map_star (toeplitzCoefficient X) b).symm
      rw [h]
      exact hcoeff (star b) x
    · rw [map_star P, map_star σ, wordToeplitzInduced_creation_single,
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint]
      exact orthogonalIsometryWordVacuumIsometry_intertwines_adjoint S
        (fockSector_letter_isometry ρ hρ σ) (fockSector_letters_orthogonal ρ hρ σ) i x

theorem fockSector_exists_unitary_intertwining_induced
    (hσ : IsIrreducibleRep σ) (hV : V ≠ ⊥) :
    ∃ T : W ≃ₗᵢ[ℂ] H, ∀ (a : D) (v : W), T (P a v) = σ a (T v) := by
  refine ⟨LinearIsometryEquiv.ofSurjective U (fockSectorWordIsometry_surjective ρ hρ σ hσ hV),
    ?_⟩
  intro a v
  exact fockSectorWordIsometry_intertwines ρ hρ σ e a v

theorem nontrivial_fockSectorVacuum_of_ne_bot (hV : V ≠ ⊥) : Nontrivial V := by
  classical
  have hExists : ∃ x : V, x ≠ 0 := by
    by_contra hn
    apply hV
    apply le_antisymm _ bot_le
    intro x hx
    have hx0 : (⟨x, hx⟩ : V) = 0 := by
      by_contra hz
      exact hn ⟨⟨x, hx⟩, hz⟩
    exact (Submodule.mem_bot ℂ).mpr (congrArg Subtype.val hx0)
  obtain ⟨x, hx⟩ := hExists
  exact ⟨⟨x, 0, hx⟩⟩

include e in
theorem fockSectorVacuumRepresentation_irreducible
    (hσ : IsIrreducibleRep σ) (hV : V ≠ ⊥) :
    letI : Nontrivial V := nontrivial_fockSectorVacuum_of_ne_bot ρ hρ σ hV
    IsIrreducibleRep π := by
  letI : Nontrivial V := nontrivial_fockSectorVacuum_of_ne_bot ρ hρ σ hV
  change IsIrreducibleRep π
  obtain ⟨T, hT⟩ := fockSector_exists_unitary_intertwining_induced ρ hρ σ e hσ hV
  have hInv (a : D) (v : H) :
      T.symm (σ a v) = P a (T.symm v) := by
    apply T.injective
    rw [T.apply_symm_apply, hT, T.apply_symm_apply]
  exact (isIrreducibleRep_wordToeplitzInduced_iff ρ hρ e π).1
    (isIrreducibleRep_of_unitaryIntertwiner σ P T.symm hInv hσ)

omit σ e in
theorem fockSector_vacuum_ne_bot_of_induced
    (e₀ : H ≃ₗᵢ[ℂ] HilbertSumL2 J ℂ) (π₀ : RepOn A H) :
    orthogonalIsometryVacuum
      (wordToeplitzRepresentationLetter ρ hρ (wordToeplitzInduced ρ hρ e₀ π₀)) ≠ ⊥ := by
  intro hBot
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  let v := wordEmptyEmbedding (I := ℕ) x
  have hMem : v ∈ orthogonalIsometryVacuum
      (wordToeplitzRepresentationLetter ρ hρ (wordToeplitzInduced ρ hρ e₀ π₀)) := by
    apply (mem_orthogonalIsometryVacuum _ _).2
    intro i
    rw [wordToeplitzRepresentationLetter, wordToeplitzInduced_creation_single]
    simpa only [ContinuousLinearMap.star_eq_adjoint] using
      (wordCreation_star_apply_empty (I := ℕ) i x)
  rw [hBot, Submodule.mem_bot] at hMem
  apply hx
  exact (wordEmptyEmbedding_adjoint_leftInverse (I := ℕ) x).symm.trans
    (show (wordEmptyEmbedding (I := ℕ) (H := H)).adjoint v = 0 by rw [hMem, map_zero])
#print axioms fockSectorVacuumRepresentation_irreducible
#print axioms fockSector_vacuum_ne_bot_of_induced
#print axioms fockSectorVacuumRepresentation
#print axioms fockSectorWordIsometry_intertwines
#print axioms fockSector_exists_unitary_intertwining_induced

end Papers.DixmierSpectra260926319v2.Certificate