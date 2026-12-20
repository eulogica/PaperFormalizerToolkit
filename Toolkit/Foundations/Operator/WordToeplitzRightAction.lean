module

public import Toolkit.Foundations.Operator.WordToeplitzFiniteRow

/-!
# Right covariance of the word Toeplitz row

Right multiplication of each column entry is represented by right
composition with the coefficient representation.
-/

@[expose] public section

noncomputable section

namespace Toolkit.Foundations.Operator

open UniformSpace
open scoped BigOperators

variable {I A H : Type*} [DecidableEq I] [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local notation "FiniteColumn" => CStarFiniteColumn I Aᵐᵒᵖ
local notation "StandardColumn" => CStarStandardColumn I A
local notation "WordOperator" => (WordHilbertSum I H →L[ℂ] WordHilbertSum I H)

theorem wordToeplitzFiniteRow_right (B : A →⋆ₐ[ℂ] WordOperator)
    (x : FiniteColumn) (a : A) :
    wordToeplitzFiniteRow B (MulOpposite.op a • x) =
      wordToeplitzFiniteRow B x * B a := by
  simp only [wordToeplitzFiniteRow_apply, WithCStarModule.equiv_smul]
  rw [Finsupp.sum_smul_index (by intro i; simp)]
  simp only [Finsupp.sum, Finset.sum_mul, smul_eq_mul, MulOpposite.unop_mul, MulOpposite.unop_op,
    map_mul, mul_assoc]

theorem wordToeplitzCompletedRow_right (B : A →⋆ₐ[ℂ] WordOperator)
    (x : StandardColumn) (a : A) :
    wordToeplitzCompletedRow B (MulOpposite.op a • x) =
      wordToeplitzCompletedRow B x * B a := by
  have hsmul : Continuous (fun y : StandardColumn => MulOpposite.op a • y) :=
    continuous_id.const_smul (MulOpposite.op a)
  have hleft : Continuous (fun y : StandardColumn =>
      wordToeplitzCompletedRow B (MulOpposite.op a • y)) :=
    (wordToeplitzCompletedRow B).continuous.comp hsmul
  have hright : Continuous (fun y : StandardColumn => wordToeplitzCompletedRow B y * B a) :=
    (wordToeplitzCompletedRow B).continuous.mul continuous_const
  refine Completion.induction_on x (isClosed_eq hleft hright) ?_
  intro y
  simpa only [← Completion.coe_smul, wordToeplitzCompletedRow_coe] using
    wordToeplitzFiniteRow_right B y a

#print axioms wordToeplitzCompletedRow_right

end Toolkit.Foundations.Operator

