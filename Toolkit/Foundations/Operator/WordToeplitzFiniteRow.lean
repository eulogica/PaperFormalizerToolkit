module

public import Toolkit.Foundations.Operator.CStarStandardColumn
public import Toolkit.Foundations.Operator.HilbertWordCoefficientRepresentation
public import Mathlib.Algebra.Module.Equiv.Opposite
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.Topology.Algebra.LinearMapCompletion

/-!
# Toeplitz creation from finite columns

A finite column acts on the word Hilbert space by summing prefix creation
followed on the right by the representation of each coefficient. Orthogonality
of prefixes gives the coefficient-valued inner-product relation. The resulting
operator norm bound extends creation to the standard completed module.
-/

@[expose] public section

noncomputable section

namespace Toolkit.Foundations.Operator

open UniformSpace
open scoped BigOperators CStarAlgebra

variable {I A H : Type*} [DecidableEq I] [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local notation "FiniteColumn" => CStarFiniteColumn I Aᵐᵒᵖ
local notation "StandardColumn" => CStarStandardColumn I A
local notation "WordOperator" => (WordHilbertSum I H →L[ℂ] WordHilbertSum I H)

/-- The finite sum of prefix operators with the represented column coefficients. -/
def wordToeplitzFiniteRow (B : A →⋆ₐ[ℂ] WordOperator) :
    FiniteColumn →ₗ[ℂ] WordOperator where
  toFun x := (WithCStarModule.equiv Aᵐᵒᵖ (I →₀ Aᵐᵒᵖ) x).sum
    (fun i a ↦ wordCreation (H := H) i * B a.unop)
  map_add' x y := by
    rw [WithCStarModule.equiv_add]
    apply Finsupp.sum_add_index'
    · intro i
      rw [MulOpposite.unop_zero, map_zero, mul_zero]
    · intro i a b
      rw [MulOpposite.unop_add, map_add, mul_add]
  map_smul' c x := by
    have hzero (i : I) : wordCreation (H := H) i * B (0 : Aᵐᵒᵖ).unop = 0 := by
      rw [MulOpposite.unop_zero, map_zero, mul_zero]
    simp only [WithCStarModule.equiv_smul, RingHom.id_apply]
    rw [Finsupp.sum_smul_index' hzero, Finsupp.smul_sum]
    simp only [MulOpposite.unop_smul, map_smul, Algebra.mul_smul_comm]

theorem wordToeplitzFiniteRow_apply (B : A →⋆ₐ[ℂ] WordOperator) (x : FiniteColumn) :
    wordToeplitzFiniteRow (I := I) (A := A) (H := H) B x =
      (WithCStarModule.equiv Aᵐᵒᵖ (I →₀ Aᵐᵒᵖ) x).sum
        (fun i a ↦ wordCreation (H := H) i * B a.unop) :=
  rfl

@[simp]
theorem wordToeplitzFiniteRow_single (B : A →⋆ₐ[ℂ] WordOperator) (i : I) (a : A) :
    wordToeplitzFiniteRow (I := I) (A := A) (H := H) B
      ((WithCStarModule.equiv Aᵐᵒᵖ (I →₀ Aᵐᵒᵖ)).symm
        (Finsupp.single i (MulOpposite.op a))) =
      wordCreation (H := H) i * B a := by
  rw [wordToeplitzFiniteRow_apply B]
  change (Finsupp.single i (MulOpposite.op a)).sum
    (fun j b ↦ wordCreation (H := H) j * B b.unop) = wordCreation (H := H) i * B a
  refine Finsupp.sum_single_index ?_
  change wordCreation (H := H) i * B 0 = 0
  rw [map_zero, mul_zero]

theorem wordCreation_star_mul_wordCreation (i j : I) :
    star (wordCreation (H := H) i) * wordCreation j = if i = j then 1 else 0 := by
  apply ContinuousLinearMap.ext
  intro v
  by_cases hij : i = j
  · subst j
    simpa only [if_true, ContinuousLinearMap.star_eq_adjoint, mul_apply_eq_comp,
      ContinuousLinearMap.one_apply] using wordCreation_adjoint_apply_wordCreation i v
  · simpa only [if_neg hij, ContinuousLinearMap.star_eq_adjoint, mul_apply_eq_comp,
      ContinuousLinearMap.zero_apply] using
        wordCreation_adjoint_apply_other (fun h : j = i => hij h.symm) v

/-- The Toeplitz inner-product relation on finitely supported columns. -/
theorem wordToeplitzFiniteRow_inner (B : A →⋆ₐ[ℂ] WordOperator) (x y : FiniteColumn) :
    star (wordToeplitzFiniteRow (I := I) (A := A) (H := H) B x) *
        wordToeplitzFiniteRow (I := I) (A := A) (H := H) B y =
      B (finiteColumnInner x y).unop := by
  let x₀ := WithCStarModule.equiv Aᵐᵒᵖ (I →₀ Aᵐᵒᵖ) x
  let y₀ := WithCStarModule.equiv Aᵐᵒᵖ (I →₀ Aᵐᵒᵖ) y
  let L : I → WordOperator := wordCreation
  have hterm (i j : I) (a b : A) :
      star (L i * B a) * (L j * B b) = if i = j then B (star a * b) else 0 := by
    calc
      star (L i * B a) * (L j * B b) = (B (star a) * (star (L i) * L j)) * B b := by
        simp only [star_mul, map_star, mul_assoc]
      _ = _ := by
        have hL : star (L i) * L j = if i = j then 1 else 0 :=
          wordCreation_star_mul_wordCreation i j
        rw [hL]
        by_cases hij : i = j
        · simp only [if_pos hij, mul_one, map_mul]
        · simp only [if_neg hij, mul_zero, zero_mul]
  rw [wordToeplitzFiniteRow_apply B x, wordToeplitzFiniteRow_apply B y,
    finiteColumnInner_unop]
  change star (∑ i ∈ x₀.support, L i * B (x₀ i).unop) *
      (∑ j ∈ y₀.support, L j * B (y₀ j).unop) =
    B (∑ j ∈ y₀.support, star (x₀ j).unop * (y₀ j).unop)
  rw [star_sum, Finset.sum_mul]
  simp only [Finset.mul_sum, hterm, map_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  calc
    (∑ i ∈ x₀.support, if i = j then B (star (x₀ i).unop * (y₀ j).unop) else 0) =
        (if j = j then B (star (x₀ j).unop * (y₀ j).unop) else 0) := by
      apply Finset.sum_eq_single j
      · intro i _ hij
        exact if_neg hij
      · intro hj
        have hx : (x₀ j).unop = 0 := congrArg MulOpposite.unop (Finsupp.notMem_support_iff.mp hj)
        simp only [ite_true, hx, star_zero, zero_mul, map_zero]
    _ = B (star (x₀ j).unop * (y₀ j).unop) := if_pos rfl

theorem norm_wordToeplitzFiniteRow_le (B : A →⋆ₐ[ℂ] WordOperator) (x : FiniteColumn) :
    ‖wordToeplitzFiniteRow (I := I) (A := A) (H := H) B x‖ ≤ ‖x‖ := by
  let T : WordOperator := wordToeplitzFiniteRow (I := I) (A := A) (H := H) B x
  change ‖T‖ ≤ ‖x‖
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  calc
    ‖T‖ ^ 2 = ‖star T * T‖ := by
      rw [CStarRing.norm_star_mul_self, pow_two]
    _ = ‖B (finiteColumnInner x x).unop‖ :=
      congrArg (fun S : WordOperator ↦ ‖S‖) (wordToeplitzFiniteRow_inner B x x)
    _ ≤ ‖(finiteColumnInner x x).unop‖ :=
      NonUnitalStarAlgHom.norm_apply_le B.toNonUnitalStarAlgHom _
    _ = ‖finiteColumnInner x x‖ := MulOpposite.norm_unop _
    _ = ‖x‖ ^ 2 := (CStarModule.norm_sq_eq Aᵐᵒᵖ (x := x)).symm

/-- The bounded finite-column creation map. -/
def wordToeplitzFiniteRowCLM (B : A →⋆ₐ[ℂ] WordOperator) :
    FiniteColumn →L[ℂ] WordOperator :=
  (wordToeplitzFiniteRow (I := I) (A := A) (H := H) B).mkContinuous 1 fun x ↦ by
    simpa only [one_mul] using norm_wordToeplitzFiniteRow_le (I := I) (A := A) (H := H) B x

/-- Creation on completed standard columns. -/
def wordToeplitzCompletedRow (B : A →⋆ₐ[ℂ] WordOperator) :
    StandardColumn →L[ℂ] WordOperator :=
  (wordToeplitzFiniteRowCLM (I := I) (A := A) (H := H) B).fromCompletion

@[simp]
theorem wordToeplitzCompletedRow_coe (B : A →⋆ₐ[ℂ] WordOperator) (x : FiniteColumn) :
    wordToeplitzCompletedRow (I := I) (A := A) (H := H) B (x : StandardColumn) =
      wordToeplitzFiniteRow (I := I) (A := A) (H := H) B x :=
  (wordToeplitzFiniteRowCLM (I := I) (A := A) (H := H) B).fromCompletion_apply_coe x

theorem norm_wordToeplitzCompletedRow_le (B : A →⋆ₐ[ℂ] WordOperator) (x : StandardColumn) :
    ‖wordToeplitzCompletedRow (I := I) (A := A) (H := H) B x‖ ≤ ‖x‖ := by
  refine Completion.induction_on x
    (isClosed_le
      (wordToeplitzCompletedRow (I := I) (A := A) (H := H) B).continuous.norm
      continuous_norm) ?_
  intro y
  simpa only [wordToeplitzCompletedRow_coe, Completion.norm_coe]
    using norm_wordToeplitzFiniteRow_le (I := I) (A := A) (H := H) B y

/-- The inner-product relation extends to the completed standard columns. -/
theorem wordToeplitzCompletedRow_inner (B : A →⋆ₐ[ℂ] WordOperator) (x y : StandardColumn) :
    star (wordToeplitzCompletedRow (I := I) (A := A) (H := H) B x) *
        wordToeplitzCompletedRow (I := I) (A := A) (H := H) B y =
      B (inner Aᵐᵒᵖ (E := StandardColumn) x y).unop := by
  let row : StandardColumn →L[ℂ] WordOperator :=
    wordToeplitzCompletedRow (I := I) (A := A) (H := H) B
  have hleft : Continuous (fun p : StandardColumn × StandardColumn ↦
      star (row p.1) * row p.2) :=
    ((row.continuous.comp continuous_fst).star).mul (row.continuous.comp continuous_snd)
  have hinner : Continuous (fun p : StandardColumn × StandardColumn ↦ inner Aᵐᵒᵖ p.1 p.2) :=
    continuous_cstarCompletedInner_apply (A := Aᵐᵒᵖ) (E := FiniteColumn)
      continuous_fst continuous_snd
  have hright : Continuous (fun p : StandardColumn × StandardColumn ↦
      B (inner Aᵐᵒᵖ p.1 p.2).unop) :=
    (map_continuous B).comp (MulOpposite.continuous_unop.comp hinner)
  refine Completion.induction_on₂ x y (isClosed_eq hleft hright) ?_
  intro v w
  have hInner : inner Aᵐᵒᵖ v w = finiteColumnInner v w := rfl
  simpa only [wordToeplitzCompletedRow_coe, cstarCompletedInner_coe, hInner]
    using wordToeplitzFiniteRow_inner (I := I) (A := A) (H := H) B v w

/-- Creation for the coefficient action with the input representation on the vacuum. -/
def wordToeplitzCreation {J : Type*} (e : H ≃ₗᵢ[ℂ] HilbertSumL2 J ℂ)
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (ρ : A →⋆ₐ[ℂ] (HilbertSumL2 I ℂ →L[ℂ] HilbertSumL2 I ℂ)) :
    StandardColumn →L[ℂ] WordOperator :=
  wordToeplitzCompletedRow (I := I) (A := A) (H := H) (wordCoefficientRepresentation e π ρ)

#print axioms wordToeplitzFiniteRow_inner
#print axioms norm_wordToeplitzCompletedRow_le
#print axioms wordToeplitzCompletedRow_inner
#print axioms wordToeplitzCreation

end Toolkit.Foundations.Operator

