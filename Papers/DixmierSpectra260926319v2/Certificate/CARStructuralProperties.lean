module

public import Toolkit.Foundations.Operator.MatrixStagesSimple
public import Toolkit.Foundations.Operator.NuclearTensorNorm
public import Toolkit.Staging.CStarTensorNorms.MatrixStages
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseCARCompletion
public import Papers.DixmierSpectra260926319v2.Certificate.ReducedPointCrossedNonTypeI
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Structural properties of the concrete CAR algebra

The existing completion supplies the dense increasing matrix stages.
Simplicity and nuclearity are proved from them. The dimension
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
specialized to the increasing system of simple full matrix algebras. It is proved in
`Toolkit.Foundations.Operator.MatrixStagesSimple`. -/
theorem murphy1990_theorem_6_1_3_simple_of_dense_full_matrix_stages
    {A : Type u} [CStarAlgebra A] (D : DenseFullMatrixStages A) :
    IsTopologicallySimpleCStarAlgebra A := by
  have hsize (n : ℕ) : NeZero (D.size n) := ⟨(D.size_pos n).ne'⟩
  exact ⟨(D.injective_embed 0).nontrivial,
    fun I _ ↦ Toolkit.Foundations.Operator.eq_bot_or_eq_top_of_dense_matrix_stages D.embed
      D.injective_embed D.dense_ranges I⟩

/-- Murphy, *C*-Algebras and Operator Theory*, Theorem 6.3.11,
specialized to the AF case of a dense increasing union of matrix stages. It is proved from the
approximation theorem in `Toolkit.Staging.CStarTensorNorms.MatrixStages`. -/
theorem murphy1990_theorem_6_3_11_nuclear_of_dense_full_matrix_stages
    {A : Type u} [CStarAlgebra A] (D : DenseFullMatrixStages A) :
    HasUniqueCStarTensorNorm.{u, u} A := by
  refine hasUniqueCStarTensorNorm_of_matrix_approximation A fun F δ hδ ↦ ?_
  have h1 (a : A) : ∃ n, ∃ m, ‖a - D.embed n m‖ ≤ δ := by
    obtain ⟨b, hb, hab⟩ := Metric.mem_closure_iff.mp (D.dense_ranges a) δ hδ
    obtain ⟨n, m, rfl⟩ := Set.mem_iUnion.mp hb
    exact ⟨n, m, (dist_eq_norm a _ ▸ hab).le⟩
  choose N hN using h1
  refine ⟨D.size (F.sup N), (D.embed (F.sup N)).toNonUnitalStarAlgHom, D.injective_embed _,
    fun a ha ↦ ?_⟩
  obtain ⟨m, hm⟩ := hN a
  obtain ⟨m', hm'⟩ := D.monotone_ranges (Finset.le_sup (f := N) ha) ⟨m, rfl⟩
  exact ⟨m', by
    change ‖a - D.embed _ m'‖ ≤ δ
    rwa [hm']⟩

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
