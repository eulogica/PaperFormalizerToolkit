module

public import Papers.DixmierSpectra260926319v2.Certificate.FockSectorCompressionRanked
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Toolkit.Foundations.Operator.WordToeplitzAlgebraAt

/-!
# The vacuum Hilbert basis selected by scalar Gram tests

The projected dense sequence gives an orthonormal basis after dropping
its zero Gram–Schmidt residuals. Its vectors realize the measurable
matrix entries obtained from the scalar row calculus.
-/

@[expose] public section

noncomputable section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Toolkit.Foundations.Operator
open CollapseS2FixedDimensionRepresentationSpace
open InnerProductSpace
open scoped CStarAlgebra

universe u w

variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H]

variable (ρ : A →⋆ₐ[ℂ] (HilbertSumL2 ℕ ℂ →L[ℂ] HilbertSumL2 ℕ ℂ))
  (hρ : Function.Injective ρ)

variable (v : ℕ → H)
  (σ : RepOn (WordToeplitzAlgebraAt (I := ℕ) (A := A) H (wordToeplitzCorrespondence ρ hρ)) H)

local notation "V" => orthogonalIsometryVacuum (wordToeplitzRepresentationLetter ρ hρ σ)

def fockSectorProjectedSequence (n : ℕ) : V :=
  Submodule.orthogonalProjectionOnto V (v n)

local notation "z" => fockSectorProjectedSequence ρ hρ v σ
local notation "K" => fockSectorProjectionGram ρ hρ v σ

omit [Nontrivial H] in
theorem fockSectorProjectionGram_eq_subtype_inner (i j : ℕ) :
    K i j = inner ℂ (z i) (z j) := rfl

theorem fockSectorResidualTest_ne_zero_iff (n : ℕ) :
    fockSectorResidualTest ρ hρ v σ n ≠ 0 ↔ gramSchmidt ℂ z n ≠ 0 := by
  rw [fockSectorResidualTest, gramSchmidtRowNormSq_eq_norm_sq z
    (fockSectorProjectionGram_eq_subtype_inner ρ hρ v σ)]
  simp

abbrev FockSectorResidualIndex :=
  {n : ℕ // fockSectorResidualTest ρ hρ v σ n ≠ 0}

def fockSectorResidualBasisVector (i : FockSectorResidualIndex ρ hρ v σ) : V :=
  gramSchmidtNormed ℂ z i.val

local notation "b" => fockSectorResidualBasisVector ρ hρ v σ

theorem orthonormal_fockSectorResidualBasisVector : Orthonormal ℂ b := by
  let index (i : FockSectorResidualIndex ρ hρ v σ) :
      {n : ℕ // gramSchmidtNormed ℂ z n ≠ 0} := by
    have h := (fockSectorResidualTest_ne_zero_iff ρ hρ v σ i.val).mp i.property
    have hNorm : (‖gramSchmidt ℂ z i.val‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)
    exact ⟨i.val, smul_ne_zero (inv_ne_zero hNorm) h⟩
  have hIndex : Function.Injective index := by
    intro i j h
    apply Subtype.ext
    have h1 : (index i).val = (index j).val := congrArg Subtype.val h
    exact h1
  exact (gramSchmidtNormed_orthonormal' (𝕜 := ℂ) z).comp index hIndex

theorem dense_span_fockSectorResidualBasisVector (hv : DenseRange v) :
    Dense (Submodule.span ℂ (Set.range b) : Set V) := by
  have hDense : Dense (Submodule.span ℂ (Set.range z) : Set V) :=
    (denseRange_fockSector_projectedSequence ρ hρ σ v hv).mono Submodule.subset_span
  rw [← span_gramSchmidt ℂ z, ← span_gramSchmidtNormed_range (𝕜 := ℂ) z] at hDense
  refine hDense.mono ?_
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  by_cases hi : fockSectorResidualTest ρ hρ v σ i ≠ 0
  · exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
  · have hz : gramSchmidt ℂ z i = 0 :=
      not_not.mp (fun h => hi ((fockSectorResidualTest_ne_zero_iff ρ hρ v σ i).mpr h))
    rw [gramSchmidtNormed, hz, smul_zero]
    exact Submodule.zero_mem _

def fockSectorResidualHilbertBasis (hv : DenseRange v) :
    HilbertBasis (FockSectorResidualIndex ρ hρ v σ) ℂ V :=
  HilbertBasis.mk (orthonormal_fockSectorResidualBasisVector ρ hρ v σ)
    (Submodule.dense_iff_topologicalClosure_eq_top.mp
      (dense_span_fockSectorResidualBasisVector ρ hρ v σ hv)).ge

theorem fockSectorResidualBasisVector_coe (i : FockSectorResidualIndex ρ hρ v σ) :
    (b i : H) = gramSchmidtNormed ℂ (fun n => fockSectorVacuumProjection ρ hρ σ (v n)) i.val := by
  let y (n : ℕ) : H := (z n : H)
  let c := gramSchmidtNormalizedRow K i.val
  have hh (k l : ℕ) : K k l = inner ℂ (y k) (y l) := rfl
  change ((gramSchmidtNormed ℂ z i.val : V) : H) = gramSchmidtNormed ℂ y i.val
  rw [← gramRowEval_gramSchmidtNormalizedRow z
      (fockSectorProjectionGram_eq_subtype_inner ρ hρ v σ) i.val,
    ← gramRowEval_gramSchmidtNormalizedRow y hh i.val]
  change Submodule.subtype V (gramRowEval z (i.val + 1) c) = gramRowEval y (i.val + 1) c
  simp only [gramRowEval_apply, map_sum, map_smul] <;> rfl

theorem fockSectorResidualCoefficient_eq_compressed
    (a : A) (i j : FockSectorResidualIndex ρ hρ v σ) :
    fockSectorResidualCoefficient ρ hρ v σ
      (toeplitzCoefficientGenerator (wordToeplitzCorrespondence ρ hρ) a) i.val j.val =
      inner ℂ (b i) (fockSectorVacuumRepresentation ρ hρ σ a (b j)) := by
  rw [fockSectorResidualCoefficient_eq_inner,
    ← fockSectorResidualBasisVector_coe ρ hρ v σ i,
    ← fockSectorResidualBasisVector_coe ρ hρ v σ j]
  rfl

#print axioms fockSectorResidualHilbertBasis
#print axioms fockSectorResidualCoefficient_eq_compressed

end Papers.DixmierSpectra260926319v2.Certificate