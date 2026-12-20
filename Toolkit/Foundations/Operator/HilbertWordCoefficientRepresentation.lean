module

public import Toolkit.Foundations.Operator.HilbertWordDecomposition
public import Toolkit.Foundations.Operator.HilbertWordLeadingRepresentation

/-!
# The coefficient action on the word Hilbert sum

The empty word carries the original representation. The nonempty words
carry the other representation amplified on the leading letter.
-/

@[expose] public section

noncomputable section

namespace Toolkit.Foundations.Operator

variable {I J H A : Type*} [DecidableEq I] [CStarAlgebra A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local notation "W" => WordHilbertSum I H
local notation "V" => HilbertSumL2 (I × List I) H
local notation "E₀" => wordEmptyEmbedding (I := I) (H := H)
local notation "E₁" => wordNonemptyEmbedding (I := I) (H := H)

def wordBlockOperator (P : H →L[ℂ] H) (Q : V →L[ℂ] V) : W →L[ℂ] W :=
  (E₀).comp (P.comp (E₀).adjoint) + (E₁).comp (Q.comp (E₁).adjoint)

theorem wordBlockOperator_apply (P : H →L[ℂ] H) (Q : V →L[ℂ] V) (v : W) :
    wordBlockOperator P Q v = E₀ (P ((E₀).adjoint v)) + E₁ (Q ((E₁).adjoint v)) := rfl

@[simp]
theorem wordEmptyEmbedding_adjoint_wordBlockOperator
    (P : H →L[ℂ] H) (Q : V →L[ℂ] V) (v : W) :
    (E₀).adjoint (wordBlockOperator P Q v) = P ((E₀).adjoint v) := by
  rw [wordBlockOperator_apply, map_add, wordEmptyEmbedding_adjoint_leftInverse,
    wordEmptyEmbedding_adjoint_apply_nonempty, add_zero]

@[simp]
theorem wordNonemptyEmbedding_adjoint_wordBlockOperator
    (P : H →L[ℂ] H) (Q : V →L[ℂ] V) (v : W) :
    (E₁).adjoint (wordBlockOperator P Q v) = Q ((E₁).adjoint v) := by
  rw [wordBlockOperator_apply, map_add, wordNonemptyEmbedding_adjoint_apply_empty,
    wordNonemptyEmbedding_adjoint_leftInverse, zero_add]

/-- Use the orthogonal decomposition to combine the two representations. -/
def wordBlockRepresentation (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (τ : A →⋆ₐ[ℂ] (V →L[ℂ] V)) :
    A →⋆ₐ[ℂ] (W →L[ℂ] W) where
  toFun a := wordBlockOperator (π a) (τ a)
  map_one' := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [wordBlockOperator_apply, map_one, ContinuousLinearMap.one_apply]
    exact word_vacuum_nonempty_decomposition v
  map_mul' a b := by
    apply ContinuousLinearMap.ext
    intro v
    change wordBlockOperator (π (a * b)) (τ (a * b)) v =
      wordBlockOperator (π a) (τ a) (wordBlockOperator (π b) (τ b) v)
    rw [wordBlockOperator_apply (π a) (τ a)]
    simp only [wordEmptyEmbedding_adjoint_wordBlockOperator,
      wordNonemptyEmbedding_adjoint_wordBlockOperator]
    simp only [wordBlockOperator_apply, map_mul, mul_apply_eq_comp]
  map_zero' := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [wordBlockOperator_apply, map_zero, ContinuousLinearMap.zero_apply, add_zero]
  map_add' a b := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [wordBlockOperator_apply, map_add, ContinuousLinearMap.add_apply]
    abel
  commutes' c := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [wordBlockOperator_apply, AlgHomClass.commutes, ContinuousLinearMap.algebraMap_apply,
      map_smul, ← smul_add, word_vacuum_nonempty_decomposition]
  map_star' a := by
    simp only [wordBlockOperator, map_star, ContinuousLinearMap.star_eq_adjoint, map_add,
      ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
      ContinuousLinearMap.comp_assoc]

/-- The Hilbert-space coefficient action in the word model. -/
def wordCoefficientRepresentation (e : H ≃ₗᵢ[ℂ] HilbertSumL2 J ℂ)
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (ρ : A →⋆ₐ[ℂ] (HilbertSumL2 I ℂ →L[ℂ] HilbertSumL2 I ℂ)) :
    A →⋆ₐ[ℂ] (W →L[ℂ] W) :=
  wordBlockRepresentation π (wordLeadingRepresentation e ρ)

theorem wordCoefficientRepresentation_vacuum (e : H ≃ₗᵢ[ℂ] HilbertSumL2 J ℂ)
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (ρ : A →⋆ₐ[ℂ] (HilbertSumL2 I ℂ →L[ℂ] HilbertSumL2 I ℂ))
    (a : A) (x : H) :
    wordCoefficientRepresentation e π ρ a (E₀ x) = E₀ (π a x) := by
  change wordBlockOperator (π a) (wordLeadingRepresentation e ρ a) (E₀ x) = _
  simp only [wordBlockOperator_apply, wordEmptyEmbedding_adjoint_leftInverse,
    wordNonemptyEmbedding_adjoint_apply_empty, map_zero, add_zero]

#print axioms wordCoefficientRepresentation_vacuum

end Toolkit.Foundations.Operator
