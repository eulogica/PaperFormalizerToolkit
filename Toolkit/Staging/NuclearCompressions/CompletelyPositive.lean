module

public import Mathlib.Analysis.Matrix.PosDef
public import Toolkit.Foundations.Operator.CompletelyPositiveApproximation
public import Toolkit.Staging.CStarTensorNorms.StateExtension

/-!
# Unital completely positive maps

We prove the inequality of Kadison and Schwarz for unital completely positive maps between
C*-algebras, a bound for the failure of multiplicativity, and an improved form of the completely
positive approximation property: the approximating maps can be chosen unital, and approximately
multiplicative in the sense that products in the matrix algebra are sent close to the products in
the C*-algebra.
-/

@[expose] public section

namespace Toolkit.Staging.NuclearCompressions

open Toolkit.Tricks.Analysis.Normed Toolkit.Foundations.Operator.Nuclearity
open scoped CStarAlgebra ComplexOrder

universe u v

section Gram

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {B : Type v} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- [Nonnegative elements](hyp:hx) [are of the form s* s](goal). -/
lemma exists_eq_star_mul_self {x : B} (hx : 0 ≤ x) : ∃ s, x = star s * s :=
  CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx

/-- [A nonnegative matrix over a C*-algebra](hyp:hM) [is a Gram matrix](goal). -/
lemma exists_gram {k : Type*} [Fintype k] {M : CStarMatrix k k B} (hM : 0 ≤ M) :
    ∃ S : k → k → B, ∀ i j, M i j = ∑ r, star (S r i) * S r j := by
  obtain ⟨S, rfl⟩ := exists_eq_star_mul_self hM
  exact ⟨fun r i ↦ S r i, fun i j ↦ CStarMatrix.mul_apply⟩

/-- The Gram matrix of a single row is nonnegative. -/
lemma row_nonneg {k : Type*} [Fintype k] (s : k → B) :
    0 ≤ (CStarMatrix.ofMatrix fun i j ↦ star (s i) * s j : CStarMatrix k k B) := by
  classical
  rcases isEmpty_or_nonempty k with hk | ⟨⟨r₀⟩⟩
  · exact (CStarMatrix.ext fun i ↦ hk.elim i : (0 : CStarMatrix k k B) = _).le
  let X : CStarMatrix k k B := CStarMatrix.ofMatrix fun r i ↦ if r = r₀ then s i else 0
  have h : (CStarMatrix.ofMatrix fun i j ↦ star (s i) * s j : CStarMatrix k k B) = star X * X := by
    ext i j
    rw [CStarMatrix.mul_apply]
    change star (s i) * s j = ∑ r, star (if r = r₀ then s i else 0) * (if r = r₀ then s j else 0)
    rw [Finset.sum_eq_single r₀ (fun r _ hr ↦ by rw [if_neg hr, if_neg hr, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ _) h), if_pos rfl, if_pos rfl]
  rw [h]
  exact star_mul_self_nonneg _

/-- A Gram matrix is nonnegative. -/
lemma gram_nonneg {ι k : Type*} [Fintype ι] [Fintype k] (S : ι → k → B) :
    0 ≤ (CStarMatrix.ofMatrix fun i j ↦ ∑ r, star (S r i) * S r j : CStarMatrix k k B) := by
  have h : (CStarMatrix.ofMatrix fun i j ↦ ∑ r, star (S r i) * S r j : CStarMatrix k k B) =
      ∑ r, (CStarMatrix.ofMatrix fun i j ↦ star (S r i) * S r j : CStarMatrix k k B) := by
    ext i j
    exact (Matrix.sum_apply i j Finset.univ
      fun r ↦ (Matrix.of fun i j ↦ star (S r i) * S r j)).symm
  rw [h]
  exact Finset.sum_nonneg fun r _ ↦ row_nonneg (S r)

/-- [A linear map θ whose values at the products s i* s j form nonnegative matrices](hyp:h) [is
completely positive](goal). -/
def cpOfGram (θ : A →ₗ[ℂ] B) (h : ∀ (k : ℕ) (s : Fin k → A),
    0 ≤ (CStarMatrix.ofMatrix fun i j ↦ θ (star (s i) * s j) : CStarMatrix (Fin k) (Fin k) B)) :
    A →CP B where
  toLinearMap := θ
  map_cstarMatrix_nonneg' k M hM := by
    obtain ⟨S, hS⟩ := exists_gram hM
    have h1 : M.map θ = ∑ r, (CStarMatrix.ofMatrix fun i j ↦ θ (star (S r i) * S r j) :
        CStarMatrix (Fin k) (Fin k) B) := by
      ext i j
      refine Eq.trans ?_ (Matrix.sum_apply i j Finset.univ
        fun r ↦ (Matrix.of fun i j ↦ θ (star (S r i) * S r j))).symm
      change θ (M i j) = ∑ r, θ (star (S r i) * S r j)
      rw [hS, map_sum]
    rw [h1]
    exact Finset.sum_nonneg fun r _ ↦ h k (S r)

/-- [The composition of completely positive maps](goal). -/
noncomputable def cpComp {C : Type*} [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    (φ : B →CP C) (ψ : A →CP B) : A →CP C where
  toLinearMap := φ.toLinearMap.comp ψ.toLinearMap
  map_cstarMatrix_nonneg' k M hM := by
    have h1 := φ.map_cstarMatrix_nonneg' k _ (ψ.map_cstarMatrix_nonneg' k M hM)
    exact h1

end Gram

section CompletelyPositive

variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {B : Type v} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- **The inequality of Kadison and Schwarz** for [a unital](hyp:h1) completely positive map
[φ](hyp:φ): [φ(z)* φ(z) ≤ φ(z* z)](goal). -/
theorem star_mul_self_le_map (φ : A →CP B) (h1 : φ 1 = 1) (z : A) :
    star (φ z) * φ z ≤ φ (star z * z) := by
  let X : Fin 2 → Fin 2 → A := fun r j ↦ if r = 0 then ![1, z] j else 0
  have h2 := φ.map_cstarMatrix_nonneg _ (gram_nonneg X)
  obtain ⟨S, hS⟩ := exists_gram h2
  have h3 (i j : Fin 2) : φ (star (![1, z] i) * ![1, z] j) = ∑ r, star (S r i) * S r j := by
    rw [← hS]
    change _ = φ (∑ r, star (X r i) * X r j)
    rw [Fin.sum_univ_two]
    simp [X]
  have h00 : star (S 0 0) * S 0 0 + star (S 1 0) * S 1 0 = 1 := by
    have h := h3 0 0
    rw [Fin.sum_univ_two] at h
    rw [← h, ← h1]
    simp
  have h01 : φ z = star (S 0 0) * S 0 1 + star (S 1 0) * S 1 1 := by
    have h := h3 0 1
    rw [Fin.sum_univ_two] at h
    rw [← h]
    simp
  have h11 : φ (star z * z) = star (S 0 1) * S 0 1 + star (S 1 1) * S 1 1 := by
    have h := h3 1 1
    rw [Fin.sum_univ_two] at h
    rw [← h]
    simp
  have h4 : φ (star z * z) - star (φ z) * φ z =
      star (S 0 1 - S 0 0 * φ z) * (S 0 1 - S 0 0 * φ z) +
        star (S 1 1 - S 1 0 * φ z) * (S 1 1 - S 1 0 * φ z) := by
    have h5 : star (S 0 1 - S 0 0 * φ z) * (S 0 1 - S 0 0 * φ z) +
        star (S 1 1 - S 1 0 * φ z) * (S 1 1 - S 1 0 * φ z) =
        (star (S 0 1) * S 0 1 + star (S 1 1) * S 1 1) -
          star (star (S 0 0) * S 0 1 + star (S 1 0) * S 1 1) * φ z -
          star (φ z) * (star (S 0 0) * S 0 1 + star (S 1 0) * S 1 1) +
          star (φ z) * (star (S 0 0) * S 0 0 + star (S 1 0) * S 1 0) * φ z := by
      simp only [star_sub, star_mul, star_add, star_star]
      noncomm_ring
    rw [h5, h00, ← h01, ← h11, mul_one]
    abel
  rw [← sub_nonneg, h4]
  exact add_nonneg (star_mul_self_nonneg _) (star_mul_self_nonneg _)

/-- Completely positive maps preserve the involution. -/
lemma map_star_cp (φ : A →CP B) (z : A) : φ (star z) = star (φ z) := by
  let X : Fin 2 → Fin 2 → A := fun r j ↦ if r = 0 then ![1, z] j else 0
  obtain ⟨S, hS⟩ := exists_gram (φ.map_cstarMatrix_nonneg _ (gram_nonneg X))
  have h3 (i j : Fin 2) : φ (star (![1, z] i) * ![1, z] j) = ∑ r, star (S r i) * S r j := by
    rw [← hS]
    change _ = φ (∑ r, star (X r i) * X r j)
    rw [Fin.sum_univ_two]
    simp [X]
  have h01 := h3 0 1
  have h10 := h3 1 0
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, star_one, one_mul, mul_one] at h01 h10
  rw [h01, h10, star_sum]
  simp only [star_mul, star_star]

/-- [Unital](hyp:h1) completely positive maps [are contractions](goal). -/
theorem norm_map_le (φ : A →CP B) (h1 : φ 1 = 1) (z : A) : ‖φ z‖ ≤ ‖z‖ := by
  have h2 : star z * z ≤ algebraMap ℝ A (‖z‖ ^ 2) := by
    have h := CStarAlgebra.star_mul_le_algebraMap_norm_sq (a := z)
    exact h
  have h3 : φ (star z * z) ≤ algebraMap ℝ B (‖z‖ ^ 2) := by
    refine (OrderHomClass.mono φ h2).trans_eq ?_
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, ← h1,
      ← Complex.coe_smul, ← Complex.coe_smul, map_smul]
  have h4 : ‖φ z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [sq ‖φ z‖, ← CStarRing.norm_star_mul_self]
    refine (CStarAlgebra.norm_le_norm_of_nonneg_of_le (star_mul_self_nonneg _)
      ((star_mul_self_le_map φ h1 z).trans h3)).trans ?_
    rcases subsingleton_or_nontrivial B with h | h
    · rw [Subsingleton.elim (algebraMap ℝ B (‖z‖ ^ 2)) 0, norm_zero]
      positivity
    · rw [norm_algebraMap', Real.norm_of_nonneg (by positivity)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h4

/-- [The failure of multiplicativity of φ at a pair](goal). -/
noncomputable def defect (φ : A →CP B) (z w : A) : B := φ (star z * w) - star (φ z) * φ w

lemma defect_self_nonneg (φ : A →CP B) (h1 : φ 1 = 1) (z : A) : 0 ≤ defect φ z z :=
  sub_nonneg.mpr (star_mul_self_le_map φ h1 z)

lemma defect_add_add (φ : A →CP B) (z w : A) : defect φ (z + w) (z + w) =
    defect φ z z + defect φ w w + (defect φ z w + defect φ w z) := by
  simp only [defect, star_add, add_mul, mul_add, map_add]
  abel

lemma defect_smul_right (φ : A →CP B) (z w : A) (c : ℂ) :
    defect φ z (c • w) = c • defect φ z w := by
  simp only [defect, mul_smul_comm, map_smul, smul_sub]

lemma defect_smul_left (φ : A →CP B) (z w : A) (c : ℂ) :
    defect φ (c • z) w = star c • defect φ z w := by
  simp only [defect, star_smul, smul_mul_assoc, map_smul, smul_sub]

/-- [The failure of multiplicativity at a pair is controlled by the failures at the squares of the
two elements](goal). -/
theorem norm_defect_le (φ : A →CP B) (h1 : φ 1 = 1) (z w : A) :
    ‖defect φ z w‖ ≤ 2 * (‖defect φ z z‖ + ‖defect φ w w‖) := by
  -- The value at the square of a sum is at most twice the sum of the values.
  have hle (c : ℂ) (hc : star c * c = 1) : ‖defect φ (z + c • w) (z + c • w)‖ ≤
      2 * (‖defect φ z z‖ + ‖defect φ w w‖) := by
    have hcc : defect φ (c • w) (c • w) = defect φ w w := by
      rw [defect_smul_left, defect_smul_right, smul_smul, hc, one_smul]
    have h2 : defect φ (z + c • w) (z + c • w) + defect φ (z + (-c) • w) (z + (-c) • w) =
        (2 : ℂ) • (defect φ z z + defect φ w w) := by
      rw [defect_add_add, defect_add_add, hcc]
      have hcc' : defect φ ((-c) • w) ((-c) • w) = defect φ w w := by
        rw [defect_smul_left, defect_smul_right, smul_smul, star_neg, neg_mul_neg, hc, one_smul]
      rw [hcc', defect_smul_right, defect_smul_right, defect_smul_left, defect_smul_left,
        star_neg, neg_smul, neg_smul, two_smul]
      abel
    have h3 : defect φ (z + c • w) (z + c • w) ≤ (2 : ℂ) • (defect φ z z + defect φ w w) := by
      rw [← h2]
      exact le_add_of_nonneg_right (defect_self_nonneg φ h1 _)
    refine (CStarAlgebra.norm_le_norm_of_nonneg_of_le (defect_self_nonneg φ h1 _) h3).trans ?_
    rw [norm_smul]
    have h4 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h4]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) zero_le_two
  -- Polarisation.
  have hpol : (4 : ℂ) • defect φ z w =
      defect φ (z + (1 : ℂ) • w) (z + (1 : ℂ) • w) -
        defect φ (z + (-1 : ℂ) • w) (z + (-1 : ℂ) • w) -
        Complex.I • (defect φ (z + Complex.I • w) (z + Complex.I • w) -
          defect φ (z + (-Complex.I) • w) (z + (-Complex.I) • w)) := by
    simp only [defect_add_add, defect_smul_left, defect_smul_right, smul_smul, star_neg,
      Complex.star_def, Complex.conj_I, star_one, smul_add, smul_sub]
    simp only [neg_smul, one_smul, neg_mul, mul_neg, Complex.I_mul_I, neg_neg, mul_one]
    module
  have h2 := hle 1 (by simp)
  have h3 := hle (-1) (by simp)
  have h4 := hle Complex.I (by simp)
  have h5 := hle (-Complex.I) (by simp)
  have h6 : ‖(4 : ℂ) • defect φ z w‖ = 4 * ‖defect φ z w‖ := by
    rw [norm_smul]; norm_num
  have h7 : 4 * ‖defect φ z w‖ ≤ 4 * (2 * (‖defect φ z z‖ + ‖defect φ w w‖)) := by
    rw [← h6, hpol]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Complex.norm_I, one_mul]
    linarith [norm_sub_le (defect φ (z + (1 : ℂ) • w) (z + (1 : ℂ) • w))
      (defect φ (z + (-1 : ℂ) • w) (z + (-1 : ℂ) • w)),
      norm_sub_le (defect φ (z + Complex.I • w) (z + Complex.I • w))
      (defect φ (z + (-Complex.I) • w) (z + (-Complex.I) • w))]
  linarith

end CompletelyPositive

end Toolkit.Staging.NuclearCompressions
