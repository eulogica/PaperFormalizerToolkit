module

public import Toolkit.Foundations.Operator.WordToeplitzLetterGenerators
public import Toolkit.Foundations.Operator.WordToeplitzLetterCovariance

/-!
# Letter isometries in arbitrary word Toeplitz representations

The inner product of two one-entry columns detects their indices.
The Toeplitz relations make the images of the unit columns
isometries with orthogonal ranges in each unital representation.
-/

@[expose] public section

noncomputable section

namespace Toolkit.Foundations.Operator

open UniformSpace

universe u i w

variable {A : Type u} {I : Type i} [DecidableEq I]
  [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

local notation "E" => CStarStandardColumn I A
local notation "F" => CStarFiniteColumn I Aᵐᵒᵖ
local notation "L" => HilbertSumL2 I ℂ

theorem wordToeplitzColumn_inner_unop (i j : I) (a b : A) :
    (inner Aᵐᵒᵖ (wordToeplitzColumn i a) (wordToeplitzColumn j b)).unop =
      if i = j then star a * b else 0 := by
  let f := WithCStarModule.equiv Aᵐᵒᵖ (I →₀ Aᵐᵒᵖ)
  let x := f.symm (Finsupp.single i (MulOpposite.op a))
  let y := f.symm (Finsupp.single j (MulOpposite.op b))
  change (inner Aᵐᵒᵖ (x : E) (y : E)).unop = _
  rw [cstarCompletedInner_coe]
  change (finiteColumnInner x y).unop = _
  change ((Finsupp.single j (MulOpposite.op b)).sum
    (fun k t => t * star (Finsupp.single i (MulOpposite.op a) k))).unop = _
  rw [Finsupp.sum_single_index (zero_mul _), MulOpposite.unop_mul, MulOpposite.unop_star]
  by_cases hij : i = j
  · subst j
    simp [Finsupp.single_eq_same, MulOpposite.unop_op]
  · simp only [Finsupp.single_eq_of_ne (Ne.symm hij), MulOpposite.unop_zero,
      MulOpposite.unop_op, star_zero, zero_mul, if_neg hij]

variable {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def wordToeplitzRepresentationCoefficient
    (ρ : A →⋆ₐ[ℂ] (L →L[ℂ] L)) (hρ : Function.Injective ρ)
    (σ : UniversalToeplitzAlgebra.{u, max u i, w} (wordToeplitzCorrespondence ρ hρ) →⋆ₐ[ℂ]
      (H →L[ℂ] H)) : A →⋆ₐ[ℂ] (H →L[ℂ] H) :=
  σ.comp (toeplitzCoefficient.{u, max u i, w} (wordToeplitzCorrespondence ρ hρ))

def wordToeplitzRepresentationLetter
    (ρ : A →⋆ₐ[ℂ] (L →L[ℂ] L)) (hρ : Function.Injective ρ)
    (σ : UniversalToeplitzAlgebra.{u, max u i, w} (wordToeplitzCorrespondence ρ hρ) →⋆ₐ[ℂ]
      (H →L[ℂ] H)) (i : I) : H →L[ℂ] H :=
  σ (toeplitzCreationGenerator.{u, max u i, w} (wordToeplitzCorrespondence ρ hρ)
    (wordToeplitzColumn i (1 : A)))

private theorem representationLetter_star_mul_of_inner
    {D B : Type*} [CStarAlgebra D] [CStarAlgebra B]
    (σ : D →⋆ₐ[ℂ] B) (coeff : A →⋆ₐ[ℂ] D) (cre : E → D)
    (hinner : ∀ x y : E, star (cre x) * cre y = coeff (inner Aᵐᵒᵖ x y).unop)
    (i j : I) :
    star (σ (cre (wordToeplitzColumn i (1 : A)))) * σ (cre (wordToeplitzColumn j (1 : A))) =
      if i = j then 1 else 0 := by
  let x : E := wordToeplitzColumn i (1 : A)
  let y : E := wordToeplitzColumn j (1 : A)
  change star (σ (cre x)) * σ (cre y) = _
  calc
    star (σ (cre x)) * σ (cre y) = σ (star (cre x) * cre y) := by
      simp only [map_star, map_mul]
    _ = σ (coeff (inner Aᵐᵒᵖ x y).unop) := congrArg (fun d : D ↦ σ d) (hinner x y)
    _ = _ := by
      change σ (coeff (inner Aᵐᵒᵖ (wordToeplitzColumn i (1 : A))
        (wordToeplitzColumn j (1 : A))).unop) = _
      rw [wordToeplitzColumn_inner_unop]
      by_cases hij : i = j
      · simp only [if_pos hij, star_one, mul_one, map_one]
      · simp only [if_neg hij, map_zero]

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 120000 in
theorem wordToeplitzRepresentationLetter_adjoint_mul
    (ρ : A →⋆ₐ[ℂ] (L →L[ℂ] L)) (hρ : Function.Injective ρ)
    (σ : UniversalToeplitzAlgebra.{u, max u i, w} (wordToeplitzCorrespondence ρ hρ) →⋆ₐ[ℂ]
      (H →L[ℂ] H)) (i j : I) :
    (wordToeplitzRepresentationLetter ρ hρ σ i).adjoint *
      wordToeplitzRepresentationLetter ρ hρ σ j =
      if i = j then 1 else 0 := by
  let X := wordToeplitzCorrespondence (I := I) (A := A) ρ hρ
  let D := UniversalToeplitzAlgebra.{u, max u i, w} X
  let coeff : A →⋆ₐ[ℂ] D := toeplitzCoefficient.{u, max u i, w} X
  let cre : E → D := toeplitzCreationGenerator.{u, max u i, w} X
  have hinner (x y : E) : star (cre x) * cre y = coeff (inner Aᵐᵒᵖ x y).unop :=
    toeplitzCreationGenerator_inner.{u, max u i, w} X x y
  rw [← ContinuousLinearMap.star_eq_adjoint]
  exact representationLetter_star_mul_of_inner (D := D) (B := H →L[ℂ] H)
    σ coeff cre hinner i j

#print axioms wordToeplitzRepresentationLetter_adjoint_mul

end Toolkit.Foundations.Operator

