module

public import Toolkit.Foundations.Operator.WordToeplitzLeftAction
public import Toolkit.Foundations.Operator.UniversalToeplitzAlgebra

/-!
# Induction into the word representation of the universal Toeplitz algebra

The completed standard columns carry the left action of the leading
representation. The word coefficient and row creation operators give
a Toeplitz representation for each vacuum representation.
-/

@[expose] public section

noncomputable section

namespace Toolkit.Foundations.Operator

universe u i j h

variable {A : Type u} {I : Type i} [DecidableEq I]
  [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

local notation:max "WordVacuum[" n "]" => HilbertSumL2 n ℂ
local notation:max "WordColumn[" n "," R "]" => CStarStandardColumn n R
local notation:max "WordOperator[" n "," V "]" =>
  (WordHilbertSum n V →L[ℂ] WordHilbertSum n V)

section Induction

set_option maxHeartbeats 2000000

/-- The standard-column correspondence with the faithful leading action. -/
def wordToeplitzCorrespondence
    (ρ : A →⋆ₐ[ℂ] (WordVacuum[I] →L[ℂ] WordVacuum[I])) (hρ : Function.Injective ρ) :
    RightHilbertCorrespondence A (WordColumn[I,A]) where
  leftAction := wordColumnLeftAction (I := I) (A := A) ρ hρ
  left_commutes_right := wordColumnLeftAction_right (I := I) (A := A) ρ hρ
  left_adjoint := wordColumnLeftAction_adjoint (I := I) (A := A) ρ hρ

local notation:max "WordCorrespondence[" n "," R "," f "," hf "]" =>
  (wordToeplitzCorrespondence (I := n) (A := R) f hf)

variable (ρ : A →⋆ₐ[ℂ] (WordVacuum[I] →L[ℂ] WordVacuum[I])) (hρ : Function.Injective ρ)

variable {J : Type j} {H : Type h}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def concreteWordToeplitzRepresentation
    (e : H ≃ₗᵢ[ℂ] HilbertSumL2 J ℂ) (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    ToeplitzRepresentation WordCorrespondence[I,A,ρ,hρ] (WordHilbertSum I H) where
  coefficient := wordCoefficientRepresentation (I := I) (J := J) (A := A) (H := H) e π ρ
  creation := (wordToeplitzCreation (I := I) (J := J) (A := A) (H := H) e π ρ).toLinearMap
  creation_inner :=
    wordToeplitzCompletedRow_inner (I := I) (A := A) (H := H)
      (wordCoefficientRepresentation (I := I) (J := J) (A := A) (H := H) e π ρ)
  coefficient_creation := fun a x =>
    (wordToeplitzCompletedRow_left (I := I) (A := A) (J := J) (H := H) ρ hρ e π a x).symm
  creation_coefficient := fun a x =>
    (wordToeplitzCompletedRow_right (I := I) (A := A) (H := H)
      (wordCoefficientRepresentation (I := I) (J := J) (A := A) (H := H) e π ρ) x a).symm

/-- Toeplitz induction for a fixed vacuum representation. -/
def wordToeplitzInduced
    (e : H ≃ₗᵢ[ℂ] HilbertSumL2 J ℂ) (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    UniversalToeplitzAlgebra.{u, max u i, max i h} WordCorrespondence[I,A,ρ,hρ]
      →⋆ₐ[ℂ] WordOperator[I,H] :=
  Classical.choose
    (toeplitz_existsUnique_lift.{u, max u i, max i h} (H := WordHilbertSum I H)
      WordCorrespondence[I,A,ρ,hρ]
      (concreteWordToeplitzRepresentation (I := I) (A := A) (J := J) (H := H) ρ hρ e π)).exists

variable (e : H ≃ₗᵢ[ℂ] HilbertSumL2 J ℂ) (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))

@[simp]
theorem wordToeplitzInduced_coefficient (a : A) :
    wordToeplitzInduced (I := I) (A := A) (J := J) (H := H) ρ hρ e π
        (toeplitzCoefficientGenerator.{u, max u i, max i h} WordCorrespondence[I,A,ρ,hρ] a) =
      wordCoefficientRepresentation (I := I) (A := A) (J := J) (H := H) e π ρ a := by
  have hspec := Classical.choose_spec
    (toeplitz_existsUnique_lift.{u, max u i, max i h} (H := WordHilbertSum I H)
      WordCorrespondence[I,A,ρ,hρ]
      (concreteWordToeplitzRepresentation (I := I) (A := A) (J := J) (H := H) ρ hρ e π)).exists
  exact hspec.1 a

@[simp]
theorem wordToeplitzInduced_creation (x : WordColumn[I,A]) :
    wordToeplitzInduced (I := I) (A := A) (J := J) (H := H) ρ hρ e π
        (toeplitzCreationGenerator.{u, max u i, max i h} WordCorrespondence[I,A,ρ,hρ] x) =
      wordToeplitzCreation (I := I) (A := A) (J := J) (H := H) e π ρ x := by
  have hspec := Classical.choose_spec
    (toeplitz_existsUnique_lift.{u, max u i, max i h} (H := WordHilbertSum I H)
      WordCorrespondence[I,A,ρ,hρ]
      (concreteWordToeplitzRepresentation (I := I) (A := A) (J := J) (H := H) ρ hρ e π)).exists
  exact hspec.2 x

theorem wordToeplitzInduced_creation_single (i : I) :
    wordToeplitzInduced (I := I) (A := A) (J := J) (H := H) ρ hρ e π
        (toeplitzCreationGenerator.{u, max u i, max i h} WordCorrespondence[I,A,ρ,hρ]
          (wordToeplitzColumn i (1 : A))) =
      wordCreation (I := I) (H := H) i := by
  rw [wordToeplitzInduced_creation, wordToeplitzCreation, wordToeplitzCompletedRow_column,
    map_one, mul_one]

end Induction

#print axioms wordToeplitzInduced_creation_single

end Toolkit.Foundations.Operator
