module

public import Toolkit.Foundations.Operator.NuclearTensorNorm
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseCARCompletion
public import Papers.DixmierSpectra260926319v2.Certificate.ReducedPointCrossedNonTypeI
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Structural properties of the concrete CAR algebra

The existing completion supplies the dense increasing matrix stages. Two
separately named results supply simplicity and nuclearity. The dimension
estimate uses the injective finite-stage maps themselves.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Toolkit.Foundations.Operator.Nuclearity Toolkit.Tricks.Analysis.Normed
open scoped Matrix.Norms.L2Operator

universe u

/-- A dense increasing union of unital full matrix images. -/
structure DenseFullMatrixStages (A : Type u) [CStarAlgebra A] where
  size : ℕ → ℕ
  size_pos : ∀ n, 0 < size n
  embed : (n : ℕ) → Matrix (Fin (size n)) (Fin (size n)) ℂ →⋆ₐ[ℂ] A
  injective_embed : ∀ n, Function.Injective (embed n)
  monotone_ranges : Monotone (fun n => Set.range (embed n))
  dense_ranges : Dense (⋃ n, Set.range (embed n))

/-- Murphy, *C*-Algebras and Operator Theory*, Theorem 6.1.3,
specialized to the increasing system of simple full matrix algebras. -/
axiom murphy1990_theorem_6_1_3_simple_of_dense_full_matrix_stages
    {A : Type u} [CStarAlgebra A] (D : DenseFullMatrixStages A) :
    IsTopologicallySimpleCStarAlgebra A

/-- Murphy, *C*-Algebras and Operator Theory*, Theorem 6.3.11,
specialized to the AF case of a dense increasing union of matrix stages. -/
axiom murphy1990_theorem_6_3_11_nuclear_of_dense_full_matrix_stages
    {A : Type u} [CStarAlgebra A] (D : DenseFullMatrixStages A) :
    HasUniqueCStarTensorNorm.{u, u} A

/-- The verified dense matrix stages for the concrete CAR completion. -/
noncomputable def carDenseFullMatrixStages : DenseFullMatrixStages CARAlgebra where
  size n := 2 ^ n
  size_pos n := by positivity
  embed := carInclusion
  injective_embed n := (carInclusion_isometry n).injective
  monotone_ranges := by
    intro n m hnm x hx
    obtain ⟨a, rfl⟩ := hx
    exact ⟨carStageMap n m hnm a,
      DFunLike.congr_fun (carInclusion_comp hnm) a⟩
  dense_ranges := dense_iUnion_carInclusion

theorem carAlgebra_simple : IsTopologicallySimpleCStarAlgebra CARAlgebra :=
  murphy1990_theorem_6_1_3_simple_of_dense_full_matrix_stages carDenseFullMatrixStages

theorem carAlgebra_nuclear : HasUniqueCStarTensorNorm.{0, 0} CARAlgebra :=
  murphy1990_theorem_6_3_11_nuclear_of_dense_full_matrix_stages carDenseFullMatrixStages

theorem carAlgebra_not_finiteDimensional : ¬ FiniteDimensional ℂ CARAlgebra := by
  intro h
  letI : FiniteDimensional ℂ CARAlgebra := h
  let n := Module.finrank ℂ CARAlgebra
  have hbound : Module.finrank ℂ (CARMatrix n) ≤ n :=
    LinearMap.finrank_le_finrank_of_injective
      (f := (carInclusion n).toAlgHom.toLinearMap) (carInclusion_isometry n).injective
  have hsize : 2 ^ n * 2 ^ n ≤ n := by
    simpa [CARMatrix, Module.finrank_matrix] using hbound
  have hpos : 0 < 2 ^ n := by positivity
  exact (not_le_of_gt n.lt_two_pow_self)
    ((Nat.le_mul_of_pos_right (2 ^ n) hpos).trans hsize)

theorem carAlgebra_antiliminary (π : IrreducibleRepresentation CARAlgebra)
    {a : CARAlgebra} (ha : IsCompactOperator (π.val.hom a)) : a = 0 :=
  eq_zero_of_irreducibleRepresentation_compact_of_simple carAlgebra_simple
    carAlgebra_not_finiteDimensional π ha

#print axioms carAlgebra_simple
#print axioms carAlgebra_nuclear
#print axioms carAlgebra_antiliminary

end Papers.DixmierSpectra260926319v2.Certificate
