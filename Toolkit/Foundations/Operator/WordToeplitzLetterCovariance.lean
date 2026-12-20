module

public import Toolkit.Foundations.Operator.WordToeplitzInduction
public import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Letter covariance for the word Toeplitz correspondence

The left translate of a unit column is the norm sum of the unit columns
weighted by the corresponding leading-operator column. The same
covariance holds in operator norm in every representation of the
universal Toeplitz algebra.
-/

@[expose] public section

noncomputable section

namespace Toolkit.Foundations.Operator

open scoped BigOperators

universe u i w h

variable {I : Type i} {A : Type u} [DecidableEq I]
  [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

local notation "L" => HilbertSumL2 I ℂ
local notation "E" => CStarStandardColumn I A

local notation "W" => WordHilbertSum I L

/-- The left translate of a singleton unit column, as a sum in the completed column norm. -/
theorem hasSum_wordColumnLeftAction_unitColumn
    (ρ : A →⋆ₐ[ℂ] (L →L[ℂ] L)) (hρ : Function.Injective ρ) (a : A) (j : I) :
    HasSum (fun k : I ↦ (ρ a (lp.single 2 j (1 : ℂ))) k • wordToeplitzColumn k (1 : A))
      (wordColumnLeftAction ρ hρ a (wordToeplitzColumn j (1 : A))) := by
  let M : E →ₗᵢ[ℂ] (W →L[ℂ] W) :=
    wordToeplitzCompletedRowIsometry
      (wordFaithfulCoefficient (I := I) ρ) (wordFaithfulCoefficient_injective (I := I) ρ hρ)
  have hM (x : E) : M x = wordFaithfulRow (I := I) ρ x := rfl
  have hunit (k : I) :
      wordFaithfulRow (I := I) ρ (wordToeplitzColumn k (1 : A)) = wordCreation (H := L) k := by
    rw [wordFaithfulRow, wordToeplitzCompletedRow_column, map_one, mul_one]
  have htarget :
      M (wordColumnLeftAction ρ hρ a (wordToeplitzColumn j (1 : A))) =
        wordVectorCreation (LinearIsometryEquiv.refl ℂ L) (ρ a (lp.single 2 j (1 : ℂ))) := by
    rw [hM, wordColumnLeftAction_apply, wordFaithfulRow_left, hunit,
      ← wordVectorCreation_single (LinearIsometryEquiv.refl ℂ L) j]
    exact wordCoefficientRepresentation_mul_vectorCreation
      (LinearIsometryEquiv.refl ℂ L) ρ ρ a (lp.single 2 j (1 : ℂ))
  refine (M.isometry.isUniformInducing.isInducing.hasSum_iff
    (fun k : I ↦ (ρ a (lp.single 2 j (1 : ℂ))) k • wordToeplitzColumn k (1 : A))
    (wordColumnLeftAction ρ hρ a (wordToeplitzColumn j (1 : A)))).1 ?_
  change HasSum (fun k : I ↦ M ((ρ a (lp.single 2 j (1 : ℂ))) k • wordToeplitzColumn k (1 : A)))
    (M (wordColumnLeftAction ρ hρ a (wordToeplitzColumn j (1 : A))))
  rw [htarget]
  simpa only [map_smul, hM, hunit] using
    hasSum_wordVectorCreation (LinearIsometryEquiv.refl ℂ L) (ρ a (lp.single 2 j (1 : ℂ)))

private theorem hasSum_letter_linearMap {D : Type*} [CStarAlgebra D]
    (T : E →L[ℂ] D) (c : I → ℂ) (z : I → E) (x : E) (b : D)
    (h : HasSum (fun k ↦ c k • z k) x) (hlimit : T x = b) :
    HasSum (fun k ↦ c k • T (z k)) b := by
  rw [← hlimit]
  simpa only [map_smul] using T.hasSum h

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- Coefficient multiplication of a letter in the universal Toeplitz algebra. -/
theorem hasSum_wordToeplitzLetterCreation
    (ρ : A →⋆ₐ[ℂ] (L →L[ℂ] L)) (hρ : Function.Injective ρ) (a : A) (j : I) :
    HasSum (fun k : I ↦ (ρ a (lp.single 2 j (1 : ℂ))) k •
      toeplitzCreationGenerator.{u, max u i, w} (wordToeplitzCorrespondence ρ hρ)
        (wordToeplitzColumn k (1 : A)))
      (toeplitzCoefficientGenerator.{u, max u i, w} (wordToeplitzCorrespondence ρ hρ) a *
        toeplitzCreationGenerator.{u, max u i, w} (wordToeplitzCorrespondence ρ hρ)
          (wordToeplitzColumn j (1 : A))) := by
  let X := wordToeplitzCorrespondence (I := I) (A := A) ρ hρ
  let D := UniversalToeplitzAlgebra.{u, max u i, w} X
  let cre : E →L[ℂ] D := toeplitzCreation.{u, max u i, w} X
  let z : I → E := fun k ↦ wordToeplitzColumn k (1 : A)
  let c : I → ℂ := fun k ↦ (ρ a (lp.single 2 j (1 : ℂ))) k
  let x := wordColumnLeftAction ρ hρ a (z j)
  let b : D := toeplitzCoefficientGenerator.{u, max u i, w} X a * cre (z j)
  have hlimit : cre x = b :=
    (toeplitzCoefficientGenerator_creation.{u, max u i, w} X a (z j)).symm
  exact hasSum_letter_linearMap (D := D) cre c z x b
    (hasSum_wordColumnLeftAction_unitColumn ρ hρ a j) hlimit

private theorem hasSum_letter_starAlgHom {D B : Type*} [CStarAlgebra D] [CStarAlgebra B]
    (σ : D →⋆ₐ[ℂ] B) (c : I → ℂ) (f : I → D) (a b : D)
    (h : HasSum (fun k ↦ c k • f k) (a * b)) :
    HasSum (fun k ↦ c k • σ (f k)) (σ a * σ b) := by
  let σL : D →L[ℂ] B := σ.toAlgHom.toLinearMap.mkContinuous 1 fun x ↦ by
    change ‖σ.toNonUnitalStarAlgHom x‖ ≤ 1 * ‖x‖
    simpa only [one_mul] using
      NonUnitalStarAlgHom.norm_apply_le σ.toNonUnitalStarAlgHom x
  have hσL (x : D) : σL x = σ x := rfl
  simpa only [map_smul, hσL, map_mul] using σL.hasSum h

variable {H : Type h} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- The letter covariance series converges in operator norm for every unital star representation. -/
theorem hasSum_wordToeplitzRepresentation_letter_covariance
    (ρ : A →⋆ₐ[ℂ] (L →L[ℂ] L)) (hρ : Function.Injective ρ)
    (σ : UniversalToeplitzAlgebra.{u, max u i, w} (wordToeplitzCorrespondence ρ hρ) →⋆ₐ[ℂ]
      (H →L[ℂ] H)) (a : A) (j : I) :
    HasSum (fun k : I ↦ (ρ a (lp.single 2 j (1 : ℂ))) k •
        σ (toeplitzCreationGenerator (wordToeplitzCorrespondence ρ hρ)
          (wordToeplitzColumn k (1 : A))))
      (σ (toeplitzCoefficientGenerator (wordToeplitzCorrespondence ρ hρ) a) *
        σ (toeplitzCreationGenerator (wordToeplitzCorrespondence ρ hρ)
          (wordToeplitzColumn j (1 : A)))) := by
  let X := wordToeplitzCorrespondence (I := I) (A := A) ρ hρ
  let D := UniversalToeplitzAlgebra.{u, max u i, w} X
  let c : I → ℂ := fun k ↦ (ρ a (lp.single 2 j (1 : ℂ))) k
  let f : I → D := fun k ↦ toeplitzCreationGenerator.{u, max u i, w} X (wordToeplitzColumn k 1)
  let b : D := toeplitzCoefficientGenerator.{u, max u i, w} X a
  exact hasSum_letter_starAlgHom (D := D) σ c f b (f j)
    (hasSum_wordToeplitzLetterCreation.{u, i, w} ρ hρ a j)

/-- The resulting coefficient covariance identity in the represented algebra. -/
theorem wordToeplitzRepresentation_letter_covariance
    (ρ : A →⋆ₐ[ℂ] (L →L[ℂ] L)) (hρ : Function.Injective ρ)
    (σ : UniversalToeplitzAlgebra.{u, max u i, w} (wordToeplitzCorrespondence ρ hρ) →⋆ₐ[ℂ]
      (H →L[ℂ] H)) (a : A) (j : I) :
    σ (toeplitzCoefficientGenerator (wordToeplitzCorrespondence ρ hρ) a) *
        σ (toeplitzCreationGenerator (wordToeplitzCorrespondence ρ hρ)
          (wordToeplitzColumn j (1 : A))) =
      ∑' k : I, (ρ a (lp.single 2 j (1 : ℂ))) k •
        σ (toeplitzCreationGenerator (wordToeplitzCorrespondence ρ hρ)
          (wordToeplitzColumn k (1 : A))) :=
  (hasSum_wordToeplitzRepresentation_letter_covariance ρ hρ σ a j).tsum_eq.symm

#print axioms hasSum_wordColumnLeftAction_unitColumn
#print axioms hasSum_wordToeplitzLetterCreation
#print axioms wordToeplitzRepresentation_letter_covariance

end Toolkit.Foundations.Operator
