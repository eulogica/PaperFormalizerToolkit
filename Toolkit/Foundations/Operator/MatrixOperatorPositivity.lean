module

public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.Hom
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic

/-!
# Positivity of matrices of operators

A matrix T of operators on a Hilbert space H acts on the direct sum Hⁿ. The matrix is positive if
and only if all sums Σ ⟨ξ_i, T_ij ξ_j⟩ are nonnegative. The proof uses the general fact that an
injective *-homomorphism of C*-algebras reflects positivity. -/

@[expose] public section

namespace Toolkit.Foundations.Operator

open scoped CStarAlgebra InnerProductSpace ComplexOrder

/-- [An injective *-homomorphism](hyp:hf) [reflects positivity](goal). -/
theorem nonneg_of_injective_apply_nonneg {A E : Type*} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra E] [PartialOrder A] [PartialOrder E] [StarOrderedRing A]
    [StarOrderedRing E] (f : A →⋆ₙₐ[ℂ] E) (hf : Function.Injective f) {a : A} (ha : 0 ≤ f a) :
    0 ≤ a := by
  have hfa : IsSelfAdjoint (f a) := .of_nonneg ha
  have hsa : IsSelfAdjoint a := hf ((map_star f a).trans hfa)
  have hg : Continuous (fun r : ℝ ↦ r⁺) := continuous_posPart
  have hMap : f (a⁺) = (f a)⁺ := by
    rw [CFC.posPart_def, CFC.posPart_def]
    exact f.map_cfcₙ (·⁺ : ℝ → ℝ) a hg.continuousOn (by simp) (map_continuous f) hsa hfa
  exact (CFC.posPart_eq_self a).mp (hf (hMap.trans ((CFC.posPart_eq_self (f a)).mpr ha)))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ}

/-- [The action of a matrix of operators on the direct sum Hⁿ](goal). -/
noncomputable def matrixOperatorFun (T : CStarMatrix (Fin n) (Fin n) (H →L[ℂ] H)) :
    PiLp 2 (fun _ : Fin n ↦ H) →L[ℂ] PiLp 2 (fun _ : Fin n ↦ H) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n ↦ H)).symm.toContinuousLinearMap ∘L
    (ContinuousLinearMap.pi fun i ↦ ∑ j, T i j ∘L ContinuousLinearMap.proj j) ∘L
      (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n ↦ H)).toContinuousLinearMap

omit [CompleteSpace H] in
lemma matrixOperatorFun_apply (T : CStarMatrix (Fin n) (Fin n) (H →L[ℂ] H))
    (ξ : PiLp 2 (fun _ : Fin n ↦ H)) (i : Fin n) :
    matrixOperatorFun T ξ i = ∑ j, T i j (ξ j) := by
  change (∑ j, T i j ∘L ContinuousLinearMap.proj j :
    (Fin n → H) →L[ℂ] H) (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n ↦ H) ξ) = _
  rw [sum_apply]
  rfl

omit [CompleteSpace H] in
/-- [The inner product given by a matrix of operators](goal). -/
lemma inner_matrixOperatorFun (T : CStarMatrix (Fin n) (Fin n) (H →L[ℂ] H))
    (ξ η : PiLp 2 (fun _ : Fin n ↦ H)) :
    ⟪ξ, matrixOperatorFun T η⟫_ℂ = ∑ i, ∑ j, ⟪ξ i, T i j (η j)⟫_ℂ := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [matrixOperatorFun_apply, inner_sum]

variable (H n) in
/-- [The representation of the C*-algebra of matrices of operators on the direct sum Hⁿ](goal). -/
noncomputable def matrixOperator : CStarMatrix (Fin n) (Fin n) (H →L[ℂ] H) →⋆ₙₐ[ℂ]
    (PiLp 2 (fun _ : Fin n ↦ H) →L[ℂ] PiLp 2 (fun _ : Fin n ↦ H)) where
  toFun := matrixOperatorFun
  map_smul' c T := by
    ext ξ i
    rw [matrixOperatorFun_apply]
    change _ = c • matrixOperatorFun T ξ i
    rw [matrixOperatorFun_apply, Finset.smul_sum]
    rfl
  map_zero' := by
    ext ξ i
    rw [matrixOperatorFun_apply]
    exact Finset.sum_eq_zero fun j _ ↦ rfl
  map_add' S T := by
    ext ξ i
    rw [matrixOperatorFun_apply]
    change _ = matrixOperatorFun S ξ i + matrixOperatorFun T ξ i
    rw [matrixOperatorFun_apply, matrixOperatorFun_apply, ← Finset.sum_add_distrib]
    rfl
  map_mul' S T := by
    ext ξ i
    rw [matrixOperatorFun_apply]
    change _ = matrixOperatorFun S (matrixOperatorFun T ξ) i
    rw [matrixOperatorFun_apply]
    simp only [matrixOperatorFun_apply, map_sum, CStarMatrix.mul_apply, sum_apply,
      mul_apply_eq_comp]
    exact Finset.sum_comm
  map_star' T := by
    refine (ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun ξ η ↦ ?_
    rw [← inner_conj_symm, inner_matrixOperatorFun, inner_matrixOperatorFun, map_sum,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_conj_symm, CStarMatrix.star_apply, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left]

lemma matrixOperator_injective : Function.Injective (matrixOperator H n) := by
  refine fun S T h ↦ CStarMatrix.ext fun i j ↦ ContinuousLinearMap.ext fun x ↦ ?_
  have h1 := congrArg (fun P : PiLp 2 (fun _ : Fin n ↦ H) →L[ℂ] PiLp 2 (fun _ : Fin n ↦ H) ↦
    P (PiLp.single 2 j x) i) h
  change matrixOperatorFun S _ i = matrixOperatorFun T _ i at h1
  rw [matrixOperatorFun_apply, matrixOperatorFun_apply] at h1
  have h2 (R : CStarMatrix (Fin n) (Fin n) (H →L[ℂ] H)) :
      ∑ k, R i k ((PiLp.single 2 j x : PiLp 2 (fun _ : Fin n ↦ H)) k) = R i j x := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      simp [hk]
    · exact fun h ↦ absurd (Finset.mem_univ j) h
  rwa [h2, h2] at h1

/-- **Positive matrices of operators**: [a matrix T of operators on H is positive if and only if all
sums Σ ⟨ξ_i, T_ij ξ_j⟩ are nonnegative](goal). -/
theorem nonneg_iff_inner_nonneg [PartialOrder (H →L[ℂ] H)] [StarOrderedRing (H →L[ℂ] H)]
    (T : CStarMatrix (Fin n) (Fin n) (H →L[ℂ] H)) :
    0 ≤ T ↔ ∀ ξ : Fin n → H, 0 ≤ ∑ i, ∑ j, ⟪ξ i, T i j (ξ j)⟫_ℂ := by
  have h1 : 0 ≤ matrixOperator H n T ↔ ∀ ξ : Fin n → H, 0 ≤ ∑ i, ∑ j, ⟪ξ i, T i j (ξ j)⟫_ℂ := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive]
    constructor
    · intro h ξ
      have h2 := h.inner_nonneg_right (WithLp.toLp 2 ξ)
      rwa [show matrixOperator H n T (WithLp.toLp 2 ξ) = matrixOperatorFun T (WithLp.toLp 2 ξ)
        from rfl, inner_matrixOperatorFun] at h2
    · intro h
      refine (ContinuousLinearMap.isPositive_iff_complex _).mpr fun ξ ↦ ?_
      have h2 := h ξ
      rw [← inner_matrixOperatorFun T ξ ξ, ← inner_conj_symm, RCLike.star_def.symm,
        star_nonneg_iff] at h2
      obtain ⟨h3, h4⟩ := Complex.nonneg_iff.mp h2
      exact ⟨Complex.ext rfl h4, h3⟩
  rw [← h1]
  exact ⟨fun h ↦ map_nonneg (matrixOperator H n) h,
    nonneg_of_injective_apply_nonneg _ matrixOperator_injective⟩

end Toolkit.Foundations.Operator
