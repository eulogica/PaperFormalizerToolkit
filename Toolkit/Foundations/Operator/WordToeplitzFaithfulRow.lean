module

public import Toolkit.Foundations.Operator.WordToeplitzFiniteRow
public import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# The closed row range for a faithful vacuum

A faithful coefficient representation on the vacuum makes the completed
Toeplitz row map isometric. Its operator range is therefore closed.
-/

@[expose] public section

noncomputable section

namespace Toolkit.Foundations.Operator

variable {I J A H : Type*} [DecidableEq I] [CStarAlgebra A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local notation "W" => WordHilbertSum I H
local notation "WordOperator" => (W →L[ℂ] W)
local notation "E₀" => wordEmptyEmbedding (I := I) (H := H)

theorem injective_wordCoefficientRepresentation_of_vacuum
    (e : H ≃ₗᵢ[ℂ] HilbertSumL2 J ℂ) (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (ρ : A →⋆ₐ[ℂ] (HilbertSumL2 I ℂ →L[ℂ] HilbertSumL2 I ℂ))
    (hπ : Function.Injective π) : Function.Injective (wordCoefficientRepresentation e π ρ) := by
  intro a b hab
  apply hπ
  apply ContinuousLinearMap.ext
  intro v
  have h := congrArg (fun T : WordOperator => (E₀).adjoint (T (E₀ v))) hab
  simpa only [wordCoefficientRepresentation_vacuum,
    wordEmptyEmbedding_adjoint_leftInverse] using h

variable [PartialOrder A] [StarOrderedRing A]

open scoped CStarAlgebra

theorem norm_wordToeplitzCompletedRow_of_injective (B : A →⋆ₐ[ℂ] WordOperator)
    (hB : Function.Injective B) (x : CStarStandardColumn I A) :
    ‖wordToeplitzCompletedRow B x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  calc
    ‖wordToeplitzCompletedRow B x‖ ^ 2 =
        ‖star (wordToeplitzCompletedRow B x) * wordToeplitzCompletedRow B x‖ := by
      rw [CStarRing.norm_star_mul_self, pow_two]
    _ = ‖B (inner Aᵐᵒᵖ x x).unop‖ := by rw [wordToeplitzCompletedRow_inner]
    _ = ‖(inner Aᵐᵒᵖ x x).unop‖ :=
      (NonUnitalStarAlgHom.isometry B.toNonUnitalStarAlgHom hB).norm_map_of_map_zero
        (map_zero B.toNonUnitalStarAlgHom) _
    _ = ‖inner Aᵐᵒᵖ x x‖ := MulOpposite.norm_unop _
    _ = ‖x‖ ^ 2 := (CStarModule.norm_sq_eq Aᵐᵒᵖ (x := x)).symm

/-- The faithful completed row map as a linear isometry. -/
def wordToeplitzCompletedRowIsometry (B : A →⋆ₐ[ℂ] WordOperator)
    (hB : Function.Injective B) : CStarStandardColumn I A →ₗᵢ[ℂ] WordOperator :=
  { (wordToeplitzCompletedRow B).toLinearMap with
    norm_map' := norm_wordToeplitzCompletedRow_of_injective B hB }

theorem isClosed_range_wordToeplitzCompletedRow (B : A →⋆ₐ[ℂ] WordOperator)
    (hB : Function.Injective B) : IsClosed (Set.range (wordToeplitzCompletedRow B)) :=
  (wordToeplitzCompletedRowIsometry B hB).isometry.isClosedEmbedding.isClosed_range

#print axioms isClosed_range_wordToeplitzCompletedRow

end Toolkit.Foundations.Operator

