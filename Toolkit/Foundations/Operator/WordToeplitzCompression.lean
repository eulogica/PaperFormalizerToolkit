module

public import Toolkit.Foundations.Operator.HilbertWordIntertwiner
public import Toolkit.Foundations.Operator.ToeplitzCompression
public import Toolkit.Foundations.Operator.WordToeplitzUniqueness

/-!
# Pure infiniteness of the word Toeplitz algebra

Let ρ be a faithful representation of a unital C*-algebra A on ℓ²(I) whose range contains no nonzero
compact operator. For every nonzero element y of the universal Toeplitz algebra of the
correspondence defined by ρ there is an element z with z* y* y z = 1. (A. Kumjian, *On certain
Cuntz–Pimsner algebras*, Pacific J. Math. 217 (2004), Theorem 2.8. In this case the Cuntz–Pimsner
algebra is the Toeplitz algebra.) -/

@[expose] public section

noncomputable section

namespace Toolkit.Foundations.Operator

open scoped CStarAlgebra

universe u i

variable {A : Type u} {I : Type i} [DecidableEq I]
  [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- [The product of the creations of the letters of a word takes a vacuum vector to this vector at
the word](goal). -/
lemma prod_wordCreation_apply_empty {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (w : List I) (x : H) :
    (w.map fun k ↦ wordCreation (I := I) (H := H) k).prod (wordEmptyEmbedding x) =
      lp.single (E := fun _ : List I ↦ H) 2 w x := by
  induction w with
  | nil => rfl
  | cons k w ih =>
    rw [List.map_cons, List.prod_cons]
    change wordCreation (I := I) (H := H) k
      ((w.map fun k ↦ wordCreation (I := I) (H := H) k).prod (wordEmptyEmbedding x)) = _
    rw [ih, wordCreation_apply_single]

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
-- The universal algebra of the word correspondence is unfolded here.
/-- **Pure infiniteness of the word Toeplitz algebra**: if [ρ is faithful](hyp:hρ) and [only a = 0
acts by a compact operator](hyp:hess), then for each y with [y* y ≠ 0](hyp:hy) in the universal
Toeplitz algebra [there is z with z* y* y z = 1](goal). -/
theorem exists_star_mul_mul_eq_one_word
    (ρ : A →⋆ₐ[ℂ] (HilbertSumL2 I ℂ →L[ℂ] HilbertSumL2 I ℂ)) (hρ : Function.Injective ρ)
    (hess : ∀ a : A, IsCompactOperator (ρ a) → a = 0)
    {y : UniversalToeplitzAlgebra.{u, max u i, i} (wordToeplitzCorrespondence ρ hρ)}
    (hy : star y * y ≠ 0) :
    ∃ z : UniversalToeplitzAlgebra.{u, max u i, i} (wordToeplitzCorrespondence ρ hρ),
      star z * (star y * y) * z = 1 := by
  let e := LinearIsometryEquiv.refl ℂ (HilbertSumL2 I ℂ)
  let W : HilbertSumL2 I ℂ →ₗᵢ[ℂ] WordHilbertSum I (HilbertSumL2 I ℂ) :=
    { (wordEmptyEmbedding (I := I) (H := HilbertSumL2 I ℂ)).toLinearMap with
      norm_map' := fun x ↦
        lp.norm_single (E := fun _ : List I ↦ HilbertSumL2 I ℂ) (by norm_num) [] x }
  refine exists_star_mul_mul_eq_one_toeplitz (T := concreteWordToeplitzRepresentation ρ hρ e ρ)
    (wordToeplitzInduced_coefficient ρ hρ e ρ) (wordToeplitzInduced_creation ρ hρ e ρ)
    (injective_wordToeplitzInduced ρ hρ e ρ hρ)
    (V := wordScalarColumn ρ hρ) (ρ := ρ) (inner_wordScalarColumn ρ hρ)
    (wordColumnLeftAction_scalarColumn ρ hρ) (scalarVectorsGenerate_wordScalarColumn ρ hρ) hess hρ W
    (wordCoefficientRepresentation_vacuum e ρ ρ)
    (wordToeplitzCompletedRow_star_apply_empty (wordCoefficientRepresentation e ρ ρ)) ?_ hy
  intro R hR
  refine lp.ext_continuousLinearMap (p := 2) ENNReal.ofNat_ne_top fun w ↦ ?_
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have h1 := hR (w.map fun k ↦ lp.single 2 k (1 : ℂ)) x
  rw [List.map_map] at h1
  have h2 : (w.map ((fun u ↦ (concreteWordToeplitzRepresentation ρ hρ e ρ).creation
      (wordScalarColumn ρ hρ u)) ∘ fun k ↦ lp.single 2 k (1 : ℂ))) =
        w.map fun k ↦ wordCreation (I := I) (H := HilbertSumL2 I ℂ) k := by
    refine List.map_congr_left fun k _ ↦ ?_
    change wordToeplitzCreation e ρ ρ (wordScalarColumn ρ hρ (lp.single 2 k (1 : ℂ))) = _
    rw [wordScalarColumn_single, wordToeplitzCreation, wordToeplitzCompletedRow_column, map_one,
      mul_one]
  rw [h2] at h1
  have h3 := prod_wordCreation_apply_empty w x
  exact (congrArg R h3.symm).trans h1

end Toolkit.Foundations.Operator
