module

public import Toolkit.Foundations.Operator.OrthogonalIsometryWordVacuum
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-!
# The coefficient action on the word subspace of a Toeplitz representation

Norm-convergent letter covariance shows that the vacuum is invariant.
The same covariance and the Hilbert-sum expansion show that the closed
sum of its word images is invariant under the coefficient action.
-/

@[expose] public section

noncomputable section

namespace Toolkit.Foundations.Operator

open Filter
open scoped BigOperators ENNReal Topology

variable {I A H : Type*} [DecidableEq I] [CStarAlgebra A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (S : I → H →L[ℂ] H) (B : A →⋆ₐ[ℂ] (H →L[ℂ] H))

local notation "V" => orthogonalIsometryVacuum S
local notation "W" => WordHilbertSum I V

variable (c : A → I → I → ℂ)
  (hCov : ∀ a i, HasSum (fun j => (c a i j) • S j) (B a * S i))

include hCov in
theorem orthogonalIsometryVacuum_coefficient_mem (a : A) (x : H) (hx : x ∈ V) :
    B a x ∈ V := by
  apply (mem_orthogonalIsometryVacuum S _).2
  intro i
  apply ext_inner_left ℂ
  intro y
  rw [inner_zero_right, (S i).adjoint_inner_right, ← (B a).adjoint_inner_left,
    ← ContinuousLinearMap.star_eq_adjoint, ← map_star, inner_eq_zero_symm]
  let T := (innerSL ℂ x).comp (ContinuousLinearMap.apply ℂ H y)
  have hsum := T.hasSum (hCov (star a) i)
  have hzero (j : I) : T (c (star a) i j • S j) = 0 := by
    change inner ℂ x (c (star a) i j • S j y) = 0
    have hj : inner ℂ x (S j y) = 0 := by
      rw [← (S j).adjoint_inner_left,
        (mem_orthogonalIsometryVacuum S x).1 hx j, inner_zero_left]
    rw [inner_smul_right, hj, mul_zero]
  have hsum' : HasSum (fun _ : I => (0 : ℂ)) (T (B (star a) * S i)) := by
    simpa only [hzero] using hsum
  exact hsum'.unique hasSum_zero

variable (hself : ∀ i, (S i).adjoint * S i = 1)
  (horth : ∀ i j, i ≠ j → (S i).adjoint * S j = 0)

local notation "U" => orthogonalIsometryWordVacuumIsometry S hself horth

include hCov in
theorem orthogonalIsometryWordRange_coefficient_mem (a : A) (y : H)
    (hy : y ∈ Set.range U) : B a y ∈ Set.range U := by
  let K := LinearMap.range (U).toLinearMap
  have hclosed : IsClosed (K : Set H) := (U).isometry.isClosedEmbedding.isClosed_range
  obtain ⟨v, rfl⟩ := hy
  have hpiece (w : List I) (x : V) : B a (orthogonalIsometryWord S w x) ∈ K := by
    cases w with
    | nil =>
      have hx : B a x ∈ V := orthogonalIsometryVacuum_coefficient_mem S B c hCov a x x.property
      refine ⟨lp.single (E := fun _ : List I => V) (2 : ℝ≥0∞) [] (⟨B a x, hx⟩ : V), ?_⟩
      change U (lp.single (E := fun _ : List I => V) (2 : ℝ≥0∞) [] (⟨B a x, hx⟩ : V)) =
        B a (orthogonalIsometryWord S [] x)
      simp only [orthogonalIsometryWordVacuumIsometry_single, orthogonalIsometryWord_nil_apply]
    | cons i w =>
      let z := orthogonalIsometryWord S w x
      have h := (ContinuousLinearMap.apply ℂ H z).hasSum (hCov a i)
      change HasSum (fun j => c a i j • S j z) (B a (S i z)) at h
      rw [orthogonalIsometryWord_cons_apply]
      refine hclosed.mem_of_tendsto h (Eventually.of_forall fun s => ?_)
      apply K.sum_mem
      intro j _
      apply K.smul_mem
      refine ⟨lp.single (E := fun _ : List I => V) (2 : ℝ≥0∞) (j :: w) x, ?_⟩
      change U (lp.single (E := fun _ : List I => V) (2 : ℝ≥0∞) (j :: w) x) = S j z
      rw [orthogonalIsometryWordVacuumIsometry_single, orthogonalIsometryWord_cons_apply]
  have hs := (B a).hasSum (orthogonalIsometryWordVacuumIsometry_hasSum S hself horth v)
  exact hclosed.mem_of_tendsto hs (Eventually.of_forall fun s =>
    K.sum_mem fun w _ => hpiece w (v w))

#print axioms orthogonalIsometryVacuum_coefficient_mem
#print axioms orthogonalIsometryWordRange_coefficient_mem

end Toolkit.Foundations.Operator

