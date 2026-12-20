module

public import Papers.DixmierSpectra260926319v2.Certificate.CollapseS2IrreducibleRepresentationGDelta
public import Toolkit.Foundations.Operator.WordToeplitzRepresentationLetters
public import Toolkit.Foundations.Operator.OrthogonalIsometryWordCoefficient
public import Toolkit.Foundations.Operator.WordToeplitzAlgebraAt

/-!
# Surjectivity of the vacuum word isometry in the Fock sector

A nonzero vacuum gives a nonzero closed word range. The letter,
adjoint-letter, and coefficient actions preserve this range. They
generate the represented algebra, so irreducibility makes the range
the whole Hilbert space.
-/

@[expose] public section

noncomputable section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Toolkit.Foundations.Operator
open CollapseS2FixedDimensionRepresentationSpace CollapseS2IrreducibleRepresentationGDelta
open scoped CStarAlgebra Pointwise

theorem submodule_invariant_of_dense_starGenerators
    {D H : Type*} [CStarAlgebra D]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : RepOn D H) (K : Submodule ℂ H) (hK : IsClosed (K : Set H))
    {S : Set D} (hS : Dense (StarAlgebra.adjoin ℂ S : Set D))
    (hs : ∀ a ∈ S, ∀ x ∈ K, π a x ∈ K)
    (hst : ∀ a ∈ S, ∀ x ∈ K, π (star a) x ∈ K) (a : D) (x : H) (hx : x ∈ K) :
    π a x ∈ K := by
  let Z := {a : D | ∀ x : K, π a x ∈ K}
  have hZ : IsClosed Z := by
    have heq : Z = ⋂ x : K, (fun d : D => π d x) ⁻¹' (K : Set H) := by
      ext d
      simp only [Z, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, SetLike.mem_coe]
    rw [heq]
    exact isClosed_iInter fun x => hK.preimage
      ((ContinuousLinearMap.apply ℂ H (x : H)).continuous.comp (map_continuous π))
  have hincl : (StarAlgebra.adjoin ℂ S : Set D) ⊆ Z := by
    intro d hd
    change d ∈ Algebra.adjoin ℂ (S ∪ star S) at hd
    change ∀ x : K, π d x ∈ K
    induction hd using Algebra.adjoin_induction with
    | mem g hg =>
        intro v
        rcases hg with hg | hg
        · exact hs g hg v v.property
        · have hmem : star g ∈ S := by simpa using hg
          simpa only [star_star] using hst (star g) hmem v v.property
    | algebraMap c =>
        intro v
        simp only [AlgHomClass.commutes, ContinuousLinearMap.algebraMap_apply]
        exact K.smul_mem c v.property
    | add d₀ d₁ h₀ h₁ ih₀ ih₁ =>
        intro v
        simp only [map_add, add_apply]
        exact K.add_mem (ih₀ v) (ih₁ v)
    | mul d₀ d₁ h₀ h₁ ih₀ ih₁ =>
        intro v
        simp only [map_mul, mul_apply_eq_comp]
        exact ih₀ ⟨π d₁ v, ih₁ v⟩
  exact (closure_minimal hincl hZ (hS a)) ⟨x, hx⟩

universe u i w

variable {A : Type u} {I : Type i} [DecidableEq I]
  [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H]

local notation "L" => HilbertSumL2 I ℂ

variable (ρ : A →⋆ₐ[ℂ] (L →L[ℂ] L)) (hρ : Function.Injective ρ)

local notation "X" => wordToeplitzCorrespondence ρ hρ
local notation "D" => WordToeplitzAlgebraAt (I := I) (A := A) H X

variable (σ : RepOn D H)

local notation "S" => wordToeplitzRepresentationLetter ρ hρ σ
local notation "B" => wordToeplitzRepresentationCoefficient ρ hρ σ
local notation "V" => orthogonalIsometryVacuum S

theorem fockSector_letter_isometry (i : I) : (S i).adjoint * S i = 1 := by
  simpa only [if_pos rfl] using wordToeplitzRepresentationLetter_adjoint_mul ρ hρ σ i i

theorem fockSector_letters_orthogonal (i j : I) (h : i ≠ j) :
    (S i).adjoint * S j = 0 := by
  simpa only [if_neg h] using wordToeplitzRepresentationLetter_adjoint_mul ρ hρ σ i j

def fockSectorWordIsometry : WordHilbertSum I V →ₗᵢ[ℂ] H :=
  orthogonalIsometryWordVacuumIsometry S (fockSector_letter_isometry ρ hρ σ)
    (fockSector_letters_orthogonal ρ hρ σ)

theorem fockSectorWordIsometry_surjective (hσ : IsIrreducibleRep σ) (hV : V ≠ ⊥) :
    Function.Surjective (fockSectorWordIsometry ρ hρ σ) := by
  let U := fockSectorWordIsometry ρ hρ σ
  let K := LinearMap.range U.toLinearMap
  let c (a : A) (i j : I) : ℂ := (ρ a (lp.single (E := fun _ : I => ℂ) 2 i 1)) j
  have hCov : ∀ a i, HasSum (fun j => c a i j • S j) (B a * S i) := by
    intro a i
    exact hasSum_wordToeplitzRepresentation_letter_covariance ρ hρ σ a i
  have hclosed : IsClosed (K : Set H) := U.isometry.isClosedEmbedding.isClosed_range
  have hcoeff (a : A) (x : H) (hx : x ∈ K) : B a x ∈ K :=
    orthogonalIsometryWordRange_coefficient_mem S B c hCov
      (fockSector_letter_isometry ρ hρ σ) (fockSector_letters_orthogonal ρ hρ σ) a x hx
  have hletter (i : I) (x : H) (hx : x ∈ K) : S i x ∈ K := by
    obtain ⟨v, rfl⟩ := hx
    exact ⟨wordCreation i v, orthogonalIsometryWordVacuumIsometry_intertwines_creation S
      (fockSector_letter_isometry ρ hρ σ) (fockSector_letters_orthogonal ρ hρ σ) i v⟩
  have hadj (i : I) (x : H) (hx : x ∈ K) : (S i).adjoint x ∈ K := by
    obtain ⟨v, rfl⟩ := hx
    exact ⟨(wordCreation i).adjoint v, orthogonalIsometryWordVacuumIsometry_intertwines_adjoint S
      (fockSector_letter_isometry ρ hρ σ) (fockSector_letters_orthogonal ρ hρ σ) i v⟩
  have hstable (a : D) (x : H) (hx : x ∈ K) : σ a x ∈ K := by
    refine submodule_invariant_of_dense_starGenerators σ K hclosed
      (dense_adjoin_wordToeplitzLetterGenerators ρ hρ) ?_ ?_ a x hx
    · intro b hb y hy
      rcases hb with ⟨b, rfl⟩ | ⟨i, rfl⟩
      · exact hcoeff b y hy
      · exact hletter i y hy
    · intro b hb y hy
      rcases hb with ⟨b, rfl⟩ | ⟨i, rfl⟩
      · have h : (toeplitzCoefficientGenerator X b : D) = toeplitzCoefficient X b := rfl
        rw [h, ← map_star]
        exact hcoeff (star b) y hy
      · rw [map_star, ContinuousLinearMap.star_eq_adjoint]
        exact hadj i y hy
  rcases hσ K hclosed hstable with hbot | htop
  · exfalso
    apply hV
    apply le_antisymm _ bot_le
    intro x hx
    have hxK : x ∈ K := by
      refine ⟨lp.single (E := fun _ : List I => V) 2 [] ⟨x, hx⟩, ?_⟩
      change U (lp.single (E := fun _ : List I => V) 2 [] ⟨x, hx⟩) = x
      simp only [U, fockSectorWordIsometry, orthogonalIsometryWordVacuumIsometry_single,
        orthogonalIsometryWord_nil_apply]
    rw [hbot] at hxK
    exact hxK
  · intro x
    have hx : x ∈ K := by rw [htop]; trivial
    exact hx

#print axioms fockSectorWordIsometry_surjective

end Papers.DixmierSpectra260926319v2.Certificate

