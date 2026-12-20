module

public import Toolkit.Foundations.Operator.WordToeplitzFiniteRow

/-!
# Vacuum separation for the word Toeplitz representation

The adjoint of every creation row kills the vacuum. The closed span of
the represented rank-one creation products therefore annihilates the
vacuum. For a faithful vacuum coefficient representation, its
intersection with the coefficient image is zero.
-/

@[expose] public section

noncomputable section

namespace Toolkit.Foundations.Operator

open UniformSpace
open scoped BigOperators

variable {I J A H : Type*} [DecidableEq I]
  [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local notation "Column" => CStarStandardColumn I A
local notation "W" => WordHilbertSum I H
local notation "E₀" => wordEmptyEmbedding (I := I) (H := H)

theorem wordCreation_star_apply_empty (i : I) (v : H) :
    star (wordCreation i) (E₀ v) = 0 := by
  apply lp.ext
  funext w
  simp only [ContinuousLinearMap.star_eq_adjoint, wordCreation_adjoint_apply, wordEmptyEmbedding,
    lp.singleContinuousLinearMap_apply, lp.coeFn_zero, Pi.zero_apply]
  exact lp.single_apply_ne (E := fun _ : List I => H) 2 [] v (List.cons_ne_nil i w)

theorem wordToeplitzCompletedRow_star_apply_empty (B : A →⋆ₐ[ℂ] (W →L[ℂ] W))
    (x : Column) (v : H) : star (wordToeplitzCompletedRow B x) (E₀ v) = 0 := by
  have h : Continuous (fun y : Column => star (wordToeplitzCompletedRow B y) (E₀ v)) :=
    (ContinuousLinearMap.apply ℂ W (E₀ v)).continuous.comp
      (wordToeplitzCompletedRow B).continuous.star
  refine Completion.induction_on x (isClosed_eq h continuous_const) ?_
  intro y
  simp only [wordToeplitzCompletedRow_coe, wordToeplitzFiniteRow_apply, Finsupp.sum,
    star_sum, star_mul, sum_apply, mul_apply_eq_comp, wordCreation_star_apply_empty, map_zero]
  exact Finset.sum_const_zero

theorem wordCoefficient_eq_zero_of_mem_closed_creationSpan
    (e : H ≃ₗᵢ[ℂ] HilbertSumL2 J ℂ)
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (hπ : Function.Injective π)
    (ρ : A →⋆ₐ[ℂ] (HilbertSumL2 I ℂ →L[ℂ] HilbertSumL2 I ℂ)) (a : A)
    (ha : wordCoefficientRepresentation e π ρ a ∈
      closure (Submodule.span ℂ (Set.range (fun p : Column × Column =>
        wordToeplitzCreation e π ρ p.1 * star (wordToeplitzCreation e π ρ p.2))) :
        Set (W →L[ℂ] W))) : a = 0 := by
  let B := wordCoefficientRepresentation e π ρ
  let M := wordToeplitzCompletedRow B
  let S : Set (W →L[ℂ] W) := Set.range (fun p : Column × Column => M p.1 * star (M p.2))
  apply hπ
  apply ContinuousLinearMap.ext
  intro v
  let F := ContinuousLinearMap.apply ℂ W (E₀ v)
  let K := LinearMap.ker F.toLinearMap
  have hclosed : IsClosed (K : Set (W →L[ℂ] W)) := isClosed_eq F.continuous continuous_const
  have hspan : Submodule.span ℂ S ≤ K := by
    apply Submodule.span_le.2
    rintro _ ⟨⟨x, y⟩, rfl⟩
    change (M x * star (M y)) (E₀ v) = 0
    rw [mul_apply_eq_comp, wordToeplitzCompletedRow_star_apply_empty, map_zero]
  have hmem : B a ∈ K := closure_minimal hspan hclosed ha
  change B a (E₀ v) = 0 at hmem
  rw [wordCoefficientRepresentation_vacuum] at hmem
  have hE : Function.LeftInverse (wordEmptyEmbedding (I := I) (H := H)).adjoint E₀ :=
    wordEmptyEmbedding_adjoint_leftInverse (I := I) (H := H)
  apply hE.injective
  simpa only [map_zero, zero_apply] using hmem

#print axioms wordToeplitzCompletedRow_star_apply_empty
#print axioms wordCoefficient_eq_zero_of_mem_closed_creationSpan

end Toolkit.Foundations.Operator

