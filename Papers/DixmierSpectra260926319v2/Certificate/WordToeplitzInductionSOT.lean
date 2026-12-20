module

public import Papers.DixmierSpectra260926319v2.Certificate.FockOutputSOT
public import Toolkit.Foundations.Operator.WordToeplitzInduction
public import Toolkit.Foundations.Operator.ToeplitzDenseGenerators

/-!
# Pointwise strong-operator continuity of word Toeplitz induction

Finite rows and their adjoints are continuous in the vacuum
representation. The row norm estimate gives a uniform approximation
for each completed column. Fixed conjugation gives the output coding.
-/

@[expose] public section

noncomputable section

namespace Papers.DixmierSpectra260926319v2.Certificate.FockCoefficientSOT

open UniformSpace CollapseS2FixedDimensionRepresentationSpace Toolkit.Foundations.Operator
open scoped BigOperators

private theorem continuous_eval_of_dense_normBound
    {D Y Z : Type*} [MetricSpace D] [TopologicalSpace Y] [MetricSpace Z]
    (F : D → Y → Z) {S : Set D} (hS : Dense S) {C : ℝ} (hC : 0 < C)
    (hbound : ∀ d e y, dist (F d y) (F e y) ≤ C * dist d e)
    (hc : ∀ e ∈ S, Continuous (F e)) (d : D) : Continuous (F d) := by
  apply continuous_of_uniform_approx_of_continuous
  intro u hu
  obtain ⟨ε, hε, hball⟩ := Metric.uniformity_basis_dist.mem_uniformity_iff.mp hu
  obtain ⟨e, he, hde⟩ := hS.exists_dist_lt d (div_pos hε hC)
  refine ⟨F e, hc e he, fun y => hball (F d y) (F e y) ?_⟩
  exact (hbound d e y).trans_lt <| by
    calc
      C * dist d e < C * (ε / C) := mul_lt_mul_of_pos_left hde hC
      _ = ε := by rw [mul_comm, div_mul_cancel₀ _ hC.ne']

universe u i j h k

variable {A : Type u} {I : Type i} [DecidableEq I]
  [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {H : Type h} {J : Type j}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local notation "Column" => CStarStandardColumn I A
local notation "FiniteColumn" => CStarFiniteColumn I Aᵐᵒᵖ
local notation "W" => WordHilbertSum I H

variable (e : H ≃ₗᵢ[ℂ] HilbertSumL2 J ℂ)
  (ρ : A →⋆ₐ[ℂ] (HilbertSumL2 I ℂ →L[ℂ] HilbertSumL2 I ℂ))

theorem continuous_wordToeplitzFiniteRow_eval (x : FiniteColumn) (v : W) :
    @Continuous (RepOn A H) W (pointwiseSOTTopology A H) inferInstance
      (fun π => wordToeplitzFiniteRow (wordCoefficientRepresentation e π ρ) x v) := by
  letI : TopologicalSpace (RepOn A H) := pointwiseSOTTopology A H
  simp only [wordToeplitzFiniteRow_apply, Finsupp.sum, sum_apply, mul_apply_eq_comp]
  exact continuous_finsetSum _ fun i _ =>
    (wordCreation i).continuous.comp (continuous_wordCoefficientRepresentation_eval e ρ _ v)

theorem continuous_wordToeplitzFiniteRow_star_eval (x : FiniteColumn) (v : W) :
    @Continuous (RepOn A H) W (pointwiseSOTTopology A H) inferInstance
      (fun π => star (wordToeplitzFiniteRow (wordCoefficientRepresentation e π ρ) x) v) := by
  letI : TopologicalSpace (RepOn A H) := pointwiseSOTTopology A H
  simp only [wordToeplitzFiniteRow_apply, Finsupp.sum, star_sum, star_mul, sum_apply,
    mul_apply_eq_comp]
  refine continuous_finsetSum _ fun i _ => ?_
  let a : A := ((WithCStarModule.equiv Aᵐᵒᵖ (I →₀ Aᵐᵒᵖ) x) i).unop
  simpa only [a, map_star, ContinuousLinearMap.star_eq_adjoint] using
    continuous_wordCoefficientRepresentation_eval e ρ (star a) ((wordCreation i).adjoint v)

set_option maxHeartbeats 800000 in
-- The uniform approximation elaborates the completion, operator, and pointwise SOT instances.
theorem continuous_wordToeplitzCompletedRow_eval (x : Column) (v : W) :
    @Continuous (RepOn A H) W (pointwiseSOTTopology A H) inferInstance
      (fun π => wordToeplitzCompletedRow (wordCoefficientRepresentation e π ρ) x v) := by
  letI : TopologicalSpace (RepOn A H) := pointwiseSOTTopology A H
  let coeff (π : RepOn A H) := wordCoefficientRepresentation e π ρ
  let row (π : RepOn A H) : Column →L[ℂ] (W →L[ℂ] W) :=
    wordToeplitzCompletedRow (coeff π)
  have hDense : DenseRange (fun y : FiniteColumn => (y : Column)) :=
    Completion.denseRange_coe (α := FiniteColumn)
  have hC : 0 < ‖v‖ + 1 := by positivity
  change Continuous (fun π : RepOn A H => row π x v)
  refine continuous_eval_of_dense_normBound (D := Column) (Y := RepOn A H) (Z := W)
    (fun y π => row π y v) hDense hC ?_ ?_ x
  · intro d f π
    change dist (row π d v) (row π f v) ≤ (‖v‖ + 1) * dist d f
    rw [dist_eq_norm, dist_eq_norm, ← sub_apply, ← map_sub]
    calc
      ‖row π (d - f) v‖ ≤ ‖row π (d - f)‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖d - f‖ * ‖v‖ := mul_le_mul_of_nonneg_right
        (norm_wordToeplitzCompletedRow_le (coeff π) _) (norm_nonneg _)
      _ ≤ (‖v‖ + 1) * ‖d - f‖ := by
        rw [mul_comm ‖d - f‖]
        exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  · rintro _ ⟨y, rfl⟩
    simpa only [row, coeff, wordToeplitzCompletedRow_coe] using
      continuous_wordToeplitzFiniteRow_eval e ρ y v

set_option maxHeartbeats 800000 in
-- The adjoint estimate requires the same completion and operator-space instance reductions.
theorem continuous_wordToeplitzCompletedRow_star_eval (x : Column) (v : W) :
    @Continuous (RepOn A H) W (pointwiseSOTTopology A H) inferInstance
      (fun π => star (wordToeplitzCompletedRow (wordCoefficientRepresentation e π ρ) x) v) := by
  letI : TopologicalSpace (RepOn A H) := pointwiseSOTTopology A H
  let coeff (π : RepOn A H) := wordCoefficientRepresentation e π ρ
  let row (π : RepOn A H) : Column →L[ℂ] (W →L[ℂ] W) :=
    wordToeplitzCompletedRow (coeff π)
  have hDense : DenseRange (fun y : FiniteColumn => (y : Column)) :=
    Completion.denseRange_coe (α := FiniteColumn)
  have hC : 0 < ‖v‖ + 1 := by positivity
  change Continuous (fun π : RepOn A H => star (row π x) v)
  refine continuous_eval_of_dense_normBound (D := Column) (Y := RepOn A H) (Z := W)
    (fun y π => star (row π y) v) hDense hC ?_ ?_ x
  · intro d f π
    change dist (star (row π d) v) (star (row π f) v) ≤ (‖v‖ + 1) * dist d f
    rw [dist_eq_norm, dist_eq_norm, ← sub_apply, ← star_sub, ← map_sub]
    calc
      ‖star (row π (d - f)) v‖ ≤ ‖star (row π (d - f))‖ * ‖v‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖d - f‖ * ‖v‖ := by
        rw [norm_star]
        exact mul_le_mul_of_nonneg_right
          (norm_wordToeplitzCompletedRow_le (coeff π) _) (norm_nonneg _)
      _ ≤ (‖v‖ + 1) * ‖d - f‖ := by
        rw [mul_comm ‖d - f‖]
        exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  · rintro _ ⟨y, rfl⟩
    simpa only [row, coeff, wordToeplitzCompletedRow_coe] using
      continuous_wordToeplitzFiniteRow_star_eval e ρ y v

variable (hρ : Function.Injective ρ)
  {K : Type k} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

set_option maxHeartbeats 2000000 in
-- Elaborating the transported induction requires reducing the universal Toeplitz carrier and
-- its representation instances, including in the theorem type.
theorem continuous_wordToeplitzInduced_transport (U : W ≃ₗᵢ[ℂ] K) :
    let D := UniversalToeplitzAlgebra.{u, max u i, max i h}
      (wordToeplitzCorrespondence (I := I) (A := A) ρ hρ)
    @Continuous (RepOn A H) (RepOn D K) (pointwiseSOTTopology A H) (pointwiseSOTTopology D K)
      (fun (π : RepOn A H) => transportRepresentation (D := D) (H := W) (K := K) U
        (wordToeplitzInduced (I := I) (A := A) (J := J) (H := H) ρ hρ e π)) := by
  let X : RightHilbertCorrespondence A Column :=
    wordToeplitzCorrespondence (I := I) (A := A) ρ hρ
  let D := UniversalToeplitzAlgebra.{u, max u i, max i h} X
  letI : TopologicalSpace (RepOn A H) := pointwiseSOTTopology A H
  let P (π : RepOn A H) : RepOn D W :=
    wordToeplitzInduced (I := I) (A := A) (J := J) (H := H) ρ hρ e π
  let coefGen : A → D := toeplitzCoefficientGenerator.{u, max u i, max i h} X
  let creGen : Column → D := toeplitzCreationGenerator.{u, max u i, max i h} X
  let B (π : RepOn A H) : RepOn A W :=
    wordCoefficientRepresentation (I := I) (A := A) (J := J) (H := H) e π ρ
  let M (π : RepOn A H) : Column →L[ℂ] (W →L[ℂ] W) :=
    wordToeplitzCompletedRow (I := I) (A := A) (H := H) (B π)
  have hCoef (π : RepOn A H) (a : A) : P π (coefGen a) = B π a :=
    wordToeplitzInduced_coefficient (I := I) (A := A) (J := J) (H := H) ρ hρ e π a
  have hCre (π : RepOn A H) (x : Column) : P π (creGen x) = M π x :=
    wordToeplitzInduced_creation (I := I) (A := A) (J := J) (H := H) ρ hρ e π x
  let generators : Set D := Set.range coefGen ∪ Set.range creGen
  have hdense : Dense (StarAlgebra.adjoin ℂ generators : Set D) :=
    dense_adjoin_toeplitzGenerators.{u, max u i, max i h} X
  change @Continuous (RepOn A H) (RepOn D K) (pointwiseSOTTopology A H) (pointwiseSOTTopology D K)
    (fun (π : RepOn A H) => transportRepresentation (D := D) (H := W) (K := K) U (P π))
  refine continuous_transportRepresentation_of_starGenerators
    (X := RepOn A H) (D := D) (H := W) (K := K) U P (S := generators) hdense ?_ ?_
  · intro g hg v
    change g ∈ Set.range coefGen ∪ Set.range creGen at hg
    rcases hg with ⟨a, rfl⟩ | ⟨x, rfl⟩
    · change Continuous (fun π : RepOn A H => P π (coefGen a) v)
      exact (continuous_wordCoefficientRepresentation_eval e ρ a v).congr
        (fun π => DFunLike.congr_fun (hCoef π a).symm v)
    · change Continuous (fun π : RepOn A H => P π (creGen x) v)
      exact (continuous_wordToeplitzCompletedRow_eval e ρ x v).congr
        (fun π => DFunLike.congr_fun (hCre π x).symm v)
  · intro g hg v
    change g ∈ Set.range coefGen ∪ Set.range creGen at hg
    rcases hg with ⟨a, rfl⟩ | ⟨x, rfl⟩
    · change Continuous (fun π : RepOn A H => P π (star (coefGen a)) v)
      have hStar (π : RepOn A H) : P π (star (coefGen a)) = B π (star a) :=
        (map_star (P π) (coefGen a)).trans
          ((congrArg star (hCoef π a)).trans (map_star (B π) a).symm)
      exact (continuous_wordCoefficientRepresentation_eval e ρ (star a) v).congr
        (fun π => DFunLike.congr_fun (hStar π).symm v)
    · change Continuous (fun π : RepOn A H => P π (star (creGen x)) v)
      have hStar (π : RepOn A H) : P π (star (creGen x)) = star (M π x) :=
        (map_star (P π) (creGen x)).trans (congrArg star (hCre π x))
      exact (continuous_wordToeplitzCompletedRow_star_eval e ρ x v).congr
        (fun π => DFunLike.congr_fun (hStar π).symm v)

#print axioms continuous_wordToeplitzInduced_transport

end Papers.DixmierSpectra260926319v2.Certificate.FockCoefficientSOT

