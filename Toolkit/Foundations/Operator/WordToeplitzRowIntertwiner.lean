module

public import Toolkit.Foundations.Operator.WordToeplitzFiniteRow
public import Toolkit.Foundations.Operator.HilbertWordCoefficientNaturality

/-!
# Intertwining completed Toeplitz rows

The coordinatewise extension of a vacuum intertwiner intertwines both
the completed creation row and its adjoint. The finite formulas reduce
to the coefficient, prefix, and prefix-adjoint equations.
-/

@[expose] public section

noncomputable section

namespace Toolkit.Foundations.Operator

open UniformSpace
open scoped BigOperators

variable {I A H K J₀ J₁ : Type*} [DecidableEq I]
  [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

local notation "E" => CStarStandardColumn I A
local notation "W" => WordHilbertSum I H
local notation "V" => WordHilbertSum I K
local notation "L" => HilbertSumL2 I ℂ

theorem wordPointwise_intertwines_completedRow
    (e : H ≃ₗᵢ[ℂ] HilbertSumL2 J₀ ℂ) (f : K ≃ₗᵢ[ℂ] HilbertSumL2 J₁ ℂ)
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (σ : A →⋆ₐ[ℂ] (K →L[ℂ] K))
    (ρ : A →⋆ₐ[ℂ] (L →L[ℂ] L)) (R : H →L[ℂ] K)
    (h : ∀ a v, R (π a v) = σ a (R v)) (x : E) (v : W) :
    wordPointwise (I := I) R
        (wordToeplitzCompletedRow (I := I) (A := A) (H := H)
          (wordCoefficientRepresentation e π ρ) x v) =
      wordToeplitzCompletedRow (I := I) (A := A) (H := K)
        (wordCoefficientRepresentation f σ ρ) x (wordPointwise (I := I) R v) := by
  let rowH : E →L[ℂ] (W →L[ℂ] W) :=
    wordToeplitzCompletedRow (I := I) (A := A) (H := H) (wordCoefficientRepresentation e π ρ)
  let rowK : E →L[ℂ] (V →L[ℂ] V) :=
    wordToeplitzCompletedRow (I := I) (A := A) (H := K) (wordCoefficientRepresentation f σ ρ)
  let move : W →L[ℂ] V := wordPointwise (I := I) R
  have hleft : Continuous (fun y : E ↦ move (rowH y v)) :=
    move.continuous.comp ((ContinuousLinearMap.apply ℂ W v).continuous.comp rowH.continuous)
  have hright : Continuous (fun y : E ↦ rowK y (move v)) :=
    (ContinuousLinearMap.apply ℂ V (move v)).continuous.comp rowK.continuous
  change move (rowH x v) = rowK x (move v)
  refine Completion.induction_on x (isClosed_eq hleft hright) ?_
  intro y
  simp only [rowH, rowK, move, wordToeplitzCompletedRow_coe, wordToeplitzFiniteRow_apply, Finsupp.sum,
    sum_apply, map_sum, mul_apply_eq_comp, wordPointwise_intertwines_creation,
    wordPointwise_coefficient e f π σ ρ R h]

theorem wordPointwise_intertwines_completedRow_star
    (e : H ≃ₗᵢ[ℂ] HilbertSumL2 J₀ ℂ) (f : K ≃ₗᵢ[ℂ] HilbertSumL2 J₁ ℂ)
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (σ : A →⋆ₐ[ℂ] (K →L[ℂ] K))
    (ρ : A →⋆ₐ[ℂ] (L →L[ℂ] L)) (R : H →L[ℂ] K)
    (h : ∀ a v, R (π a v) = σ a (R v)) (x : E) (v : W) :
    wordPointwise (I := I) R
        ((star (wordToeplitzCompletedRow (I := I) (A := A) (H := H)
          (wordCoefficientRepresentation e π ρ) x) : W →L[ℂ] W) v) =
      (star (wordToeplitzCompletedRow (I := I) (A := A) (H := K)
        (wordCoefficientRepresentation f σ ρ) x) : V →L[ℂ] V) (wordPointwise (I := I) R v) := by
  let rowH : E →L[ℂ] (W →L[ℂ] W) :=
    wordToeplitzCompletedRow (I := I) (A := A) (H := H) (wordCoefficientRepresentation e π ρ)
  let rowK : E →L[ℂ] (V →L[ℂ] V) :=
    wordToeplitzCompletedRow (I := I) (A := A) (H := K) (wordCoefficientRepresentation f σ ρ)
  let move : W →L[ℂ] V := wordPointwise (I := I) R
  have hleft : Continuous (fun y : E ↦ move (star (rowH y) v)) :=
    move.continuous.comp ((ContinuousLinearMap.apply ℂ W v).continuous.comp rowH.continuous.star)
  have hright : Continuous (fun y : E ↦ star (rowK y) (move v)) :=
    (ContinuousLinearMap.apply ℂ V (move v)).continuous.comp rowK.continuous.star
  have hcoef (a : A) (w : W) :
      wordPointwise (I := I) R (star (wordCoefficientRepresentation e π ρ a) w) =
        star (wordCoefficientRepresentation f σ ρ a) (wordPointwise (I := I) R w) := by
    simpa only [map_star] using wordPointwise_coefficient e f π σ ρ R h (star a) w
  have hcreate (i : I) (w : W) :
      wordPointwise (I := I) R (star (wordCreation (H := H) i) w) =
        star (wordCreation (H := K) i) (wordPointwise (I := I) R w) := by
    simpa only [ContinuousLinearMap.star_eq_adjoint] using wordPointwise_intertwines_adjoint R i w
  change move (star (rowH x) v) = star (rowK x) (move v)
  refine Completion.induction_on x (isClosed_eq hleft hright) ?_
  intro y
  simp only [rowH, rowK, move, wordToeplitzCompletedRow_coe, wordToeplitzFiniteRow_apply, Finsupp.sum,
    star_sum, star_mul, sum_apply, map_sum, mul_apply_eq_comp, hcoef, hcreate]

#print axioms wordPointwise_intertwines_completedRow
#print axioms wordPointwise_intertwines_completedRow_star

end Toolkit.Foundations.Operator

