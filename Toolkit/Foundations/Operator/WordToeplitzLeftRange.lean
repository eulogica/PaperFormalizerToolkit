module

public import Toolkit.Foundations.Operator.WordToeplitzFaithfulRow
public import Toolkit.Foundations.Operator.WordVectorCreation

/-!
# The joint row range under left coefficient multiplication

Pair a faithful word model with any other word model having the same
leading representation. The paired row map is isometric. Its closed
range contains the left translates of singleton columns by norm
summation, and hence those of all completed columns.
-/

@[expose] public section

noncomputable section

namespace Toolkit.Foundations.Operator

open UniformSpace Filter
open scoped BigOperators Topology

variable {I A H₀ H J₀ J : Type*} [DecidableEq I]
  [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local notation "L2" => HilbertSumL2
local notation "E" => CStarStandardColumn I A
local notation "F" => CStarFiniteColumn I Aᵐᵒᵖ
local notation "W₀" => WordHilbertSum I H₀
local notation "W₁" => WordHilbertSum I H

/-- A singleton column viewed in the completion. -/
def wordToeplitzColumn (i : I) (a : A) : E :=
  (((WithCStarModule.equiv Aᵐᵒᵖ (I →₀ Aᵐᵒᵖ)).symm
    (Finsupp.single i (MulOpposite.op a))) : F)

@[simp]
theorem wordToeplitzCompletedRow_column (B : A →⋆ₐ[ℂ] (W₁ →L[ℂ] W₁))
    (i : I) (b : A) :
    wordToeplitzCompletedRow B (wordToeplitzColumn i b) = wordCreation i * B b := by
  rw [wordToeplitzColumn, wordToeplitzCompletedRow_coe, wordToeplitzFiniteRow_single]

variable (e₀ : H₀ ≃ₗᵢ[ℂ] L2 J₀ ℂ) (e : H ≃ₗᵢ[ℂ] L2 J ℂ)
  (π₀ : A →⋆ₐ[ℂ] (H₀ →L[ℂ] H₀)) (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
  (ρ : A →⋆ₐ[ℂ] (L2 I ℂ →L[ℂ] L2 I ℂ))

local notation "B₀" => wordCoefficientRepresentation e₀ π₀ ρ
local notation "B₁" => wordCoefficientRepresentation e π ρ
local notation "M₀" => wordToeplitzCompletedRow B₀
local notation "M₁" => wordToeplitzCompletedRow B₁

/-- The same completed column implements left multiplication in both models. -/
theorem exists_wordToeplitzPairedRow_left (hπ₀ : Function.Injective π₀) (a : A) (x : E) :
    ∃ y : E, M₀ y = B₀ a * M₀ x ∧ M₁ y = B₁ a * M₁ x := by
  let T : E →L[ℂ] ((W₀ →L[ℂ] W₀) × (W₁ →L[ℂ] W₁)) := (M₀).prod M₁
  let S := LinearMap.range T.toLinearMap
  let U : E → ((W₀ →L[ℂ] W₀) × (W₁ →L[ℂ] W₁)) :=
    fun y => (B₀ a * M₀ y, B₁ a * M₁ y)
  have hB₀ : Function.Injective B₀ :=
    injective_wordCoefficientRepresentation_of_vacuum e₀ π₀ ρ hπ₀
  have hT : Isometry T := AddMonoidHomClass.isometry_of_norm T (by
    intro y
    change ‖(M₀ y, M₁ y)‖ = ‖y‖
    rw [Prod.norm_mk, norm_wordToeplitzCompletedRow_of_injective B₀ hB₀,
      max_eq_left (norm_wordToeplitzCompletedRow_le B₁ y)])
  have hS : IsClosed (S : Set ((W₀ →L[ℂ] W₀) × (W₁ →L[ℂ] W₁))) :=
    hT.isClosedEmbedding.isClosed_range
  have hU : Continuous U :=
    (continuous_const.mul (M₀).continuous).prodMk (continuous_const.mul (M₁).continuous)
  have hcolumn (i : I) (b : A) : U (wordToeplitzColumn i b) ∈ S := by
    let u : L2 I ℂ := ρ a (lp.single 2 i (1 : ℂ))
    have h₀ : B₀ a * M₀ (wordToeplitzColumn i b) = wordVectorCreation e₀ u * B₀ b := by
      rw [wordToeplitzCompletedRow_column, ← mul_assoc, ← wordVectorCreation_single e₀ i,
        wordCoefficientRepresentation_mul_vectorCreation]
    have h₁ : B₁ a * M₁ (wordToeplitzColumn i b) = wordVectorCreation e u * B₁ b := by
      rw [wordToeplitzCompletedRow_column, ← mul_assoc, ← wordVectorCreation_single e i,
        wordCoefficientRepresentation_mul_vectorCreation]
    have hsum : HasSum (fun j : I => T (wordToeplitzColumn j (u j • b)))
        (U (wordToeplitzColumn i b)) := by
      have hpair := ((hasSum_wordVectorCreation e₀ u).mul_right (B₀ b)).prodMk
        ((hasSum_wordVectorCreation e u).mul_right (B₁ b))
      have hterm : (fun j : I => T (wordToeplitzColumn j (u j • b))) =
          (fun j : I => (u j • wordCreation j * B₀ b, u j • wordCreation j * B₁ b)) := by
        funext j
        apply Prod.ext <;>
          simp only [T, ContinuousLinearMap.prod_apply, wordToeplitzCompletedRow_column,
            map_smul, smul_mul_assoc, mul_smul_comm]
      rw [hterm]
      simpa only [U, h₀, h₁] using hpair
    refine hS.mem_of_tendsto hsum (Eventually.of_forall fun s => ?_)
    exact ⟨∑ j ∈ s, wordToeplitzColumn j (u j • b), map_sum T _ _⟩
  have hc : IsClosed (U ⁻¹' (S : Set ((W₀ →L[ℂ] W₀) × (W₁ →L[ℂ] W₁)))) :=
    hS.preimage hU
  have hx : U x ∈ S := by
    refine Completion.induction_on x hc ?_
    intro y
    let y₀ := WithCStarModule.equiv Aᵐᵒᵖ (I →₀ Aᵐᵒᵖ) y
    have hy : U (y : E) = ∑ i ∈ y₀.support, U (wordToeplitzColumn i (y₀ i).unop) := by
      apply Prod.ext
      · simp only [U, Prod.fst_sum, wordToeplitzCompletedRow_coe,
          wordToeplitzFiniteRow_apply, Finsupp.sum, y₀, Finset.mul_sum,
          wordToeplitzCompletedRow_column]
      · simp only [U, Prod.snd_sum, wordToeplitzCompletedRow_coe,
          wordToeplitzFiniteRow_apply, Finsupp.sum, y₀, Finset.mul_sum,
          wordToeplitzCompletedRow_column]
    rw [hy]
    exact S.sum_mem (fun i _ => hcolumn i (y₀ i).unop)
  obtain ⟨y, hy⟩ := hx
  exact ⟨y, congrArg Prod.fst hy, congrArg Prod.snd hy⟩

#print axioms exists_wordToeplitzPairedRow_left

end Toolkit.Foundations.Operator

