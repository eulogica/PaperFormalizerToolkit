module

public import Toolkit.Staging.NuclearCompressions.CompletelyPositive

/-!
# The form of a completely positive map between matrix algebras

A completely positive map of matrix algebras is a finite sum of maps x ↦ W* x W. The matrices W are
read off a factorisation of the matrix of the images of the matrix units, as in the work of Choi.
-/

@[expose] public section

namespace Toolkit.Staging.NuclearCompressions

open scoped CStarAlgebra ComplexOrder Matrix

/-- [Each completely positive map between matrix algebras](hyp:χ) [is a finite sum of maps
x ↦ W* x W](goal). -/
theorem exists_kraus {k l : ℕ}
    (χ : CStarMatrix (Fin k) (Fin k) ℂ →CP CStarMatrix (Fin l) (Fin l) ℂ) :
    ∃ W : Fin k × Fin l → Matrix (Fin k) (Fin l) ℂ, ∀ x : Matrix (Fin k) (Fin k) ℂ,
      CStarMatrix.ofMatrix.symm (χ (CStarMatrix.ofMatrix x)) = ∑ r, (W r)ᴴ * x * W r := by
  rcases k with _ | k
  · refine ⟨fun _ ↦ 0, fun x ↦ ?_⟩
    have h0 : CStarMatrix.ofMatrix x = 0 := CStarMatrix.ext fun i ↦ i.elim0
    rw [h0, map_zero, Finset.sum_of_isEmpty]
    rfl
  -- The matrix of the matrix units is a Gram matrix.
  let E : Fin (k + 1) → Fin (k + 1) → CStarMatrix (Fin (k + 1)) (Fin (k + 1)) ℂ := fun i j ↦
    CStarMatrix.ofMatrix (Matrix.single i j 1)
  let X : Fin (k + 1) → Fin (k + 1) → CStarMatrix (Fin (k + 1)) (Fin (k + 1)) ℂ := fun r j ↦
    if r = 0 then E 0 j else 0
  have hE (i j : Fin (k + 1)) : ∑ r, star (X r i) * X r j = E i j := by
    rw [Finset.sum_eq_single 0 (fun r _ hr ↦ by simp only [X, if_neg hr, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [X, if_true]
    change (Matrix.single 0 i (1 : ℂ))ᴴ * Matrix.single 0 j 1 = Matrix.single i j 1
    rw [Matrix.conjTranspose_single, star_one]
    exact (Matrix.single_mul_single_same _ _ _ _ _).trans (by rw [one_mul])
  obtain ⟨S, hS⟩ := exists_gram (χ.map_cstarMatrix_nonneg _ (gram_nonneg X))
  have h1 (i j : Fin (k + 1)) : χ (E i j) = ∑ r, star (S r i) * S r j := by
    rw [← hS, ← hE]
    rfl
  refine ⟨fun r ↦ Matrix.of fun j b ↦ S r.1 j r.2 b, fun x ↦ ?_⟩
  have h2 : CStarMatrix.ofMatrix x = ∑ i, ∑ j, x i j • E i j := by
    have h3 := Matrix.matrix_eq_sum_single x
    conv_lhs => rw [h3]
    change CStarMatrix.ofMatrixₗ (R := ℂ) (∑ i, ∑ j, Matrix.single i j (x i j)) = _
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    change CStarMatrix.ofMatrix (Matrix.single i j (x i j)) =
      CStarMatrix.ofMatrix (x i j • Matrix.single i j 1)
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  have hsum {ι : Type} (s : Finset ι) (f : ι → CStarMatrix (Fin l) (Fin l) ℂ) (a b : Fin l) :
      (∑ i ∈ s, f i) a b = ∑ i ∈ s, f i a b :=
    Matrix.sum_apply a b s f
  ext a b
  change χ (CStarMatrix.ofMatrix x) a b = _
  rw [h2]
  simp only [map_sum, map_smul, h1]
  have hcomm (F : Fin (k + 1) → Fin (k + 1) → Fin (k + 1) → Fin l → ℂ) :
      ∑ i, ∑ j, ∑ r, ∑ c, F i j r c = ∑ r, ∑ c, ∑ j, ∑ i, F i j r c := by
    calc ∑ i, ∑ j, ∑ r, ∑ c, F i j r c = ∑ i, ∑ r, ∑ j, ∑ c, F i j r c :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ r, ∑ i, ∑ j, ∑ c, F i j r c := Finset.sum_comm
      _ = ∑ r, ∑ i, ∑ c, ∑ j, F i j r c :=
          Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ r, ∑ c, ∑ i, ∑ j, F i j r c := Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm
      _ = ∑ r, ∑ c, ∑ j, ∑ i, F i j r c :=
          Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ Finset.sum_comm
  have hL : (∑ i, ∑ j, x i j • ∑ r, star (S r i) * S r j) a b =
      ∑ i, ∑ j, ∑ r, ∑ c, star (S r i c a) * x i j * S r j c b := by
    rw [hsum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hsum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [CStarMatrix.smul_apply, hsum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [CStarMatrix.mul_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [CStarMatrix.star_apply, smul_eq_mul]
    ring
  rw [hL, hcomm, Matrix.sum_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  rfl

end Toolkit.Staging.NuclearCompressions
