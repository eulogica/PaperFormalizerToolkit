module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.TwoSidedIdeal.Operations

/-!
# Simplicity of a C*-algebra with a dense union of matrix algebras

Let A be a unital C*-algebra that contains unital copies of full matrix algebras whose union is
dense. Then A has no closed two-sided ideals except 0 and A. This is the case of matrix algebras in
G. J. Murphy, *C*-Algebras and Operator Theory* (1990), Theorem 6.1.3.

The proof shows that an element m of one of the matrix algebras is at distance ‖m‖ from every proper
ideal I. Otherwise ‖m − y‖² < ‖m‖² = λ for some y in I. As λ is an eigenvalue of m*m, there is a
nonzero matrix e with m*m e = λ e. The element λ − (m − y)*(m − y) is invertible and its product
with e lies in I. So e lies in I, and I contains the whole matrix algebra, because this algebra is
simple. -/

@[expose] public section

open Matrix

namespace Toolkit.Foundations.Operator

variable {A : Type*} [CStarAlgebra A]

/-- Let [j be a unital copy of a full matrix algebra](hyp:hj). If [the element y and its adjoint lie
in a proper two-sided ideal](hyp:hI,hy,hy'), then [the distance between y and a matrix is at least
the norm of the matrix](goal). -/
lemma norm_le_norm_sub_of_mem_twoSidedIdeal {n : ℕ} [NeZero n]
    {j : Matrix (Fin n) (Fin n) ℂ →⋆ₐ[ℂ] A} (hj : Function.Injective j) {I : TwoSidedIdeal A}
    (hI : I ≠ ⊤) (m : Matrix (Fin n) (Fin n) ℂ) {y : A} (hy : y ∈ I) (hy' : star y ∈ I) :
    ‖j m‖ ≤ ‖j m - y‖ := by
  let _ := CStarAlgebra.spectralOrder A
  have _ := CStarAlgebra.spectralOrderedRing A
  have hA : Nontrivial A := hj.nontrivial
  by_contra hlt
  rw [not_le] at hlt
  -- The square of the norm is an eigenvalue of `m* m`.
  let l : ℝ := ‖star (j m) * j m‖
  have hl : l = ‖j m‖ * ‖j m‖ := CStarRing.norm_star_mul_self
  have hspec : (l : ℂ) ∈ spectrum ℂ (star (j m) * j m) := by
    have h1 : l ∈ spectrum ℝ (star (j m) * j m) :=
      CStarAlgebra.norm_mem_spectrum_of_nonneg (star_mul_self_nonneg (j m))
    exact spectrum.algebraMap_mem ℂ h1
  have hdet : (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) l - star m * m).det = 0 := by
    by_contra h
    refine hspec ?_
    have h1 : IsUnit (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) l - star m * m) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)
    have h2 := h1.map j
    rwa [map_sub, map_mul, map_star, AlgHomClass.commutes] at h2
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let e : Matrix (Fin n) (Fin n) ℂ := vecMulVec v (star v)
  have he : e ≠ 0 := fun h ↦ hv (by
    funext i
    have h1 : v i * star (v i) = 0 := congrFun (congrFun h i) i
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact h2
    · exact star_eq_zero.mp h2)
  have hme : (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) l - star m * m) * e = 0 := by
    rw [Matrix.mul_vecMulVec, hv0, Matrix.zero_vecMulVec]
  have hje : (algebraMap ℂ A l - star (j m) * j m) * j e = 0 := by
    have h1 := congrArg j hme
    rwa [map_mul, map_sub, map_mul, map_star, AlgHomClass.commutes, map_zero] at h1
  -- The element `l - z* z` is invertible, and its product with `e` lies in the ideal.
  let z : A := j m - y
  have hz : ‖star z * z‖ < ‖(l : ℂ)‖ := by
    rw [CStarRing.norm_star_mul_self, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    exact (mul_self_lt_mul_self (norm_nonneg _) hlt).trans_eq hl.symm
  have hunit : IsUnit (algebraMap ℂ A l - star z * z) := by
    by_contra h
    exact absurd (spectrum.norm_le_norm_of_mem (𝕜 := ℂ) h) (not_le.mpr hz)
  have hmem : (algebraMap ℂ A l - star z * z) * j e ∈ I := by
    have h1 : (algebraMap ℂ A l - star z * z) * j e =
        (star (j m) * y + star y * j m - star y * y) * j e := by
      have h2 : (algebraMap ℂ A l - star z * z) * j e =
          (algebraMap ℂ A l - star (j m) * j m) * j e +
            (star (j m) * y + star y * j m - star y * y) * j e := by
        simp only [z, star_sub]
        noncomm_ring
      rw [h2, hje, zero_add]
    rw [h1]
    refine I.mul_mem_right _ _ (I.sub_mem (I.add_mem ?_ ?_) ?_)
    · exact I.mul_mem_left _ _ hy
    · exact I.mul_mem_right _ _ hy'
    · exact I.mul_mem_left _ _ hy
  have hemem : j e ∈ I := by
    obtain ⟨w, hw⟩ := hunit.exists_left_inv
    have h1 := I.mul_mem_left w _ hmem
    rwa [← mul_assoc, hw, one_mul] at h1
  have hcomap : I.comap j = ⊤ := by
    refine (eq_bot_or_eq_top (I.comap j)).resolve_left fun h ↦ he ?_
    have h1 : e ∈ I.comap j := (TwoSidedIdeal.mem_comap j).mpr hemem
    rwa [h, TwoSidedIdeal.mem_bot] at h1
  refine hI ((TwoSidedIdeal.one_mem_iff I).mp ?_)
  have h1 : (1 : Matrix (Fin n) (Fin n) ℂ) ∈ I.comap j := (TwoSidedIdeal.one_mem_iff _).mpr hcomap
  simpa using (TwoSidedIdeal.mem_comap j).mp h1

/-- **Simplicity of a dense union of matrix algebras**: a unital C*-algebra with [unital copies of
full matrix algebras](hyp:hj) whose [union is dense](hyp:hd) [has no closed two-sided ideals except
the trivial ones](goal). -/
theorem eq_bot_or_eq_top_of_dense_matrix_stages {ι : Type*} {size : ι → ℕ} [∀ i, NeZero (size i)]
    (j : (i : ι) → Matrix (Fin (size i)) (Fin (size i)) ℂ →⋆ₐ[ℂ] A)
    (hj : ∀ i, Function.Injective (j i)) (hd : Dense (⋃ i, Set.range (j i))) (I : TwoSidedIdeal A) :
    I = ⊥ ∨ I = ⊤ := by
  refine or_iff_not_imp_right.mpr fun hI ↦ TwoSidedIdeal.ext fun b ↦ ?_
  rw [TwoSidedIdeal.mem_bot]
  refine ⟨fun hb ↦ ?_, fun hb ↦ hb ▸ I.zero_mem⟩
  -- The square `b* b` is a self-adjoint element of the ideal.
  have hs : star b * b ∈ I := I.mul_mem_left _ _ hb
  have hs' : star (star b * b) ∈ I := by rwa [star_mul, star_star]
  refine CStarRing.star_mul_self_eq_zero_iff b |>.mp (norm_eq_zero.mp ?_)
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _)
  obtain ⟨a, ha, hab⟩ := Metric.dense_iff.mp hd (star b * b) (ε / 2) (half_pos hε)
  obtain ⟨i, m, rfl⟩ := Set.mem_iUnion.mp hab
  have h1 : ‖j i m - star b * b‖ < ε / 2 := by
    rwa [Metric.mem_ball, dist_eq_norm] at ha
  have h2 := norm_le_norm_sub_of_mem_twoSidedIdeal (hj i) hI m hs hs'
  calc ‖star b * b‖ = ‖j i m - (j i m - star b * b)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖j i m‖ + ‖j i m - star b * b‖ := norm_sub_le _ _
    _ ≤ 0 + ε := by linarith

end Toolkit.Foundations.Operator
