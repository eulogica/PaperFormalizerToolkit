module

public import Toolkit.Foundations.Operator.WordToeplitzLetterCovariance
public import Toolkit.Foundations.Operator.WordToeplitzLetterGenerators

/-!
# Columns with scalar entries

Let ρ be a faithful representation of a unital C*-algebra A on ℓ²(I). The standard right Hilbert
module of columns with entries in A contains a copy of ℓ²(I), the columns with scalar entries. The
inner product of two such columns is the inner product of the vectors, times the unit, and the left
action of a ∈ A defined by ρ takes the column of u to the column of ρ(a) u.
-/

@[expose] public section

noncomputable section

namespace Toolkit.Foundations.Operator

open scoped CStarAlgebra

universe u i

variable {I : Type i} {A : Type u} [DecidableEq I]
  [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

local notation "L" => HilbertSumL2 I ℂ
local notation "E" => CStarStandardColumn I A
local notation "W" => WordHilbertSum I (HilbertSumL2 I ℂ)
local notation "ι" => LinearIsometryEquiv.refl ℂ (HilbertSumL2 I ℂ)

/-- [The adjoint of the creation of a letter takes the coefficient of this letter in a vector
creation](goal). -/
lemma wordCreation_adjoint_wordVectorCreation (j : I) (u : HilbertSumL2 I ℂ)
    (v : WordHilbertSum I (HilbertSumL2 I ℂ)) :
    (wordCreation j).adjoint (wordVectorCreation ι u v) = u j • v := by
  refine lp.ext (funext fun w ↦ ?_)
  rw [wordCreation_adjoint_apply, wordVectorCreation_apply_cons]
  rfl

/-- [The products of vector creations and their adjoints are inner products](goal). -/
lemma star_wordVectorCreation_mul (u v : HilbertSumL2 I ℂ) :
    star (wordVectorCreation ι u) * wordVectorCreation ι v =
      algebraMap ℂ (WordHilbertSum I (HilbertSumL2 I ℂ) →L[ℂ] WordHilbertSum I (HilbertSumL2 I ℂ))
        (inner ℂ u v) := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have h1 : HasSum (fun j : I ↦ star (u j • wordCreation (H := HilbertSumL2 I ℂ) j)
      (wordVectorCreation ι v x)) (star (wordVectorCreation ι u) (wordVectorCreation ι v x)) :=
    (ContinuousLinearMap.apply ℂ W (wordVectorCreation ι v x)).hasSum
      (hasSum_wordVectorCreation ι u).star
  have h2 : HasSum (fun j : I ↦ (inner ℂ (u j) (v j) : ℂ) • x) ((inner ℂ u v : ℂ) • x) :=
    (lp.hasSum_inner (𝕜 := ℂ) u v).smul_const x
  refine (h1.congr_fun fun j ↦ ?_).unique h2
  rw [star_smul, smul_apply, ContinuousLinearMap.star_eq_adjoint,
    wordCreation_adjoint_wordVectorCreation, smul_smul, RCLike.inner_apply, mul_comm]
  rfl

section Column

variable (ρ : A →⋆ₐ[ℂ] (HilbertSumL2 I ℂ →L[ℂ] HilbertSumL2 I ℂ)) (hρ : Function.Injective ρ)

/-- The row of a unit column is the creation of a letter. -/
lemma wordFaithfulRow_unitColumn (k : I) :
    wordFaithfulRow (I := I) ρ (wordToeplitzColumn k (1 : A)) =
      wordCreation (H := HilbertSumL2 I ℂ) k := by
  rw [wordFaithfulRow, wordToeplitzCompletedRow_column, map_one, mul_one]

include hρ in
lemma wordVectorCreation_mem_range (u : HilbertSumL2 I ℂ) :
    ∃ x : CStarStandardColumn I A, wordFaithfulRow (I := I) ρ x = wordVectorCreation ι u := by
  let Mi : E →ₗᵢ[ℂ] (W →L[ℂ] W) :=
    wordToeplitzCompletedRowIsometry (wordFaithfulCoefficient (I := I) ρ)
      (wordFaithfulCoefficient_injective (I := I) ρ hρ)
  have hcl : IsClosed (LinearMap.range Mi.toLinearMap : Set (W →L[ℂ] W)) :=
    Mi.isometry.isClosedEmbedding.isClosed_range
  have h1 : wordVectorCreation ι u ∈ LinearMap.range Mi.toLinearMap := by
    refine hcl.mem_of_tendsto (hasSum_wordVectorCreation ι u)
      (Filter.Eventually.of_forall fun s ↦ ?_)
    refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ ?_
    exact ⟨wordToeplitzColumn k (1 : A), wordFaithfulRow_unitColumn ρ k⟩
  exact h1

/-- The column with scalar entries u. -/
def wordScalarColumn : HilbertSumL2 I ℂ →ₗ[ℂ] CStarStandardColumn I A where
  toFun u := Classical.choose (wordVectorCreation_mem_range ρ hρ u)
  map_add' u v := by
    refine wordFaithfulRow_injective (I := I) ρ hρ ?_
    rw [map_add, Classical.choose_spec (wordVectorCreation_mem_range ρ hρ (u + v)),
      Classical.choose_spec (wordVectorCreation_mem_range ρ hρ u),
      Classical.choose_spec (wordVectorCreation_mem_range ρ hρ v)]
    exact map_add (wordVectorCreationCLM ι) u v
  map_smul' c u := by
    refine wordFaithfulRow_injective (I := I) ρ hρ ?_
    rw [RingHom.id_apply, map_smul,
      Classical.choose_spec (wordVectorCreation_mem_range ρ hρ (c • u)),
      Classical.choose_spec (wordVectorCreation_mem_range ρ hρ u)]
    exact map_smul (wordVectorCreationCLM ι) c u

/-- [The row of a scalar column is the creation of the vector](goal). -/
lemma wordFaithfulRow_scalarColumn (u : HilbertSumL2 I ℂ) :
    wordFaithfulRow (I := I) ρ (wordScalarColumn ρ hρ u) = wordVectorCreation ι u :=
  Classical.choose_spec (wordVectorCreation_mem_range ρ hρ u)

/-- [The norm of a scalar column is at most the norm of the vector](goal). -/
lemma norm_wordScalarColumn_le (u : HilbertSumL2 I ℂ) : ‖wordScalarColumn ρ hρ u‖ ≤ ‖u‖ := by
  have h1 := norm_wordToeplitzCompletedRow_of_injective (I := I) (A := A) (H := HilbertSumL2 I ℂ)
    (wordFaithfulCoefficient (I := I) ρ) (wordFaithfulCoefficient_injective (I := I) ρ hρ)
    (wordScalarColumn ρ hρ u)
  rw [← h1]
  exact (congrArg norm (wordFaithfulRow_scalarColumn ρ hρ u)).trans_le
    (norm_wordVectorCreation_le ι u)

/-- [The scalar column of a basis vector is the unit column](goal). -/
lemma wordScalarColumn_single (k : I) :
    wordScalarColumn ρ hρ (lp.single 2 k (1 : ℂ)) = wordToeplitzColumn k (1 : A) := by
  refine wordFaithfulRow_injective (I := I) ρ hρ ?_
  rw [wordFaithfulRow_scalarColumn, wordFaithfulRow_unitColumn, wordVectorCreation_single]

/-- [The left action takes the scalar column of u to the scalar column of ρ(a) u](goal). -/
lemma wordColumnLeftAction_scalarColumn (a : A) (u : HilbertSumL2 I ℂ) :
    wordColumnLeftAction ρ hρ a (wordScalarColumn ρ hρ u) = wordScalarColumn ρ hρ (ρ a u) := by
  refine wordFaithfulRow_injective (I := I) ρ hρ ?_
  rw [wordColumnLeftAction_apply, wordFaithfulRow_left, wordFaithfulRow_scalarColumn,
    wordFaithfulRow_scalarColumn]
  exact wordCoefficientRepresentation_mul_vectorCreation ι ρ ρ a u

/-- [The inner product of two scalar columns is the inner product of the vectors](goal). -/
lemma inner_wordScalarColumn (u v : HilbertSumL2 I ℂ) :
    (inner Aᵐᵒᵖ (wordScalarColumn ρ hρ u) (wordScalarColumn ρ hρ v)).unop =
      algebraMap ℂ A (inner ℂ u v) := by
  refine wordFaithfulCoefficient_injective (I := I) ρ hρ ?_
  have h1 := wordToeplitzCompletedRow_inner (wordFaithfulCoefficient (I := I) ρ)
    (wordScalarColumn ρ hρ u) (wordScalarColumn ρ hρ v)
  refine h1.symm.trans ?_
  have h2 := star_wordVectorCreation_mul u v
  rw [← wordFaithfulRow_scalarColumn ρ hρ u, ← wordFaithfulRow_scalarColumn ρ hρ v] at h2
  exact h2.trans (AlgHomClass.commutes (wordFaithfulCoefficient (I := I) ρ) _).symm

end Column

end Toolkit.Foundations.Operator
