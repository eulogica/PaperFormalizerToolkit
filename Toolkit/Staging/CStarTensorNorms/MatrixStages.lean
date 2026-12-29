module

public import Toolkit.Staging.CStarTensorNorms.LeastNorm
public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-!
# C*-algebras approximated by full matrix algebras are nuclear

Let j be an injective *-homomorphism from the algebra of n × n matrices to A. The span of the
tensors j(m) ⊗ d in A ⊗ D is isomorphic to the C*-algebra of n × n matrices over D, so all C*-norms
agree on it. If finitely many elements of A can always be approximated by elements of the range of
one such j, then all C*-norms agree on A ⊗ D, because they are cross norms. -/

@[expose] public section

namespace Toolkit.Foundations.Operator.Nuclearity

open scoped TensorProduct CStarAlgebra Matrix

universe u v

variable {A : Type u} {D : Type v} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra D] {n : ℕ}

/-- [The map from matrices over D to A ⊗ D given by a copy j of the matrix algebra in A](goal). -/
noncomputable def matrixTensorMap (j : Matrix (Fin n) (Fin n) ℂ →⋆ₙₐ[ℂ] A) :
    CStarMatrix (Fin n) (Fin n) D →ₗ[ℂ] A ⊗[ℂ] D where
  toFun m := ∑ k, ∑ l, j (Matrix.single k l 1) ⊗ₜ[ℂ] m k l
  map_add' m m' := by
    simp only [CStarMatrix.add_apply, TensorProduct.tmul_add, Finset.sum_add_distrib]
  map_smul' c m := by
    simp only [CStarMatrix.smul_apply, TensorProduct.tmul_smul, Finset.smul_sum, RingHom.id_apply]

lemma matrixTensorMap_apply (j : Matrix (Fin n) (Fin n) ℂ →⋆ₙₐ[ℂ] A)
    (m : CStarMatrix (Fin n) (Fin n) D) :
    matrixTensorMap j m = ∑ k, ∑ l, j (Matrix.single k l 1) ⊗ₜ[ℂ] m k l := rfl

/-- [The map from matrices over D is multiplicative](goal). -/
lemma matrixTensorMap_mul (j : Matrix (Fin n) (Fin n) ℂ →⋆ₙₐ[ℂ] A)
    (m m' : CStarMatrix (Fin n) (Fin n) D) :
    matrixTensorMap j (m * m') = matrixTensorMap j m * matrixTensorMap j m' := by
  have h1 (k l k' l' : Fin n) : (j (Matrix.single k l 1) ⊗ₜ[ℂ] m k l) *
      (j (Matrix.single k' l' 1) ⊗ₜ[ℂ] m' k' l') =
        if l = k' then j (Matrix.single k l' 1) ⊗ₜ[ℂ] (m k l * m' k' l') else 0 := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, ← map_mul]
    split_ifs with h
    · rw [h, Matrix.single_mul_single_same, one_mul]
    · rw [Matrix.single_mul_single_of_ne _ _ _ _ h, map_zero, TensorProduct.zero_tmul]
  have h2 (k l : Fin n) : (j (Matrix.single k l 1) ⊗ₜ[ℂ] m k l) * matrixTensorMap j m' =
      ∑ l', j (Matrix.single k l' 1) ⊗ₜ[ℂ] (m k l * m' l l') := by
    simp only [matrixTensorMap_apply, Finset.mul_sum, h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l' _ ↦ ?_
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ l)]
  rw [matrixTensorMap_apply j m, Finset.sum_mul, matrixTensorMap_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_mul, Finset.sum_congr rfl fun l _ ↦ h2 k l, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l' _ ↦ ?_
  rw [CStarMatrix.mul_apply, TensorProduct.tmul_sum]

/-- [The map from matrices over D preserves the involution](goal). -/
lemma matrixTensorMap_star (j : Matrix (Fin n) (Fin n) ℂ →⋆ₙₐ[ℂ] A)
    (m : CStarMatrix (Fin n) (Fin n) D) :
    matrixTensorMap j (star m) = star (matrixTensorMap j m) := by
  simp only [matrixTensorMap_apply, star_sum, TensorProduct.star_tmul, ← map_star,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_single, star_one, CStarMatrix.star_apply]
  exact Finset.sum_comm

/-- [The map from matrices over D is injective](goal) for [an injective j](hyp:hj). -/
lemma matrixTensorMap_injective {j : Matrix (Fin n) (Fin n) ℂ →⋆ₙₐ[ℂ] A}
    (hj : Function.Injective j) :
    Function.Injective (matrixTensorMap j : CStarMatrix (Fin n) (Fin n) D →ₗ[ℂ] A ⊗[ℂ] D) := by
  refine (injective_iff_map_eq_zero _).mpr fun m hm ↦ ?_
  let c : (Fin n × Fin n) →₀ D := Finsupp.equivFunOnFinite.symm fun x ↦ m x.1 x.2
  let w : Matrix (Fin n) (Fin n) ℂ ⊗[ℂ] D :=
    c.sum fun x d ↦ Matrix.stdBasis ℂ (Fin n) (Fin n) x ⊗ₜ[ℂ] d
  have h1 : LinearMap.rTensor D (j : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] A) w = 0 := by
    rw [← hm, matrixTensorMap_apply]
    change LinearMap.rTensor D _ (c.sum _) = _
    rw [Finsupp.sum_fintype _ _ fun x ↦ TensorProduct.tmul_zero _ _, map_sum,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [LinearMap.rTensor_tmul, Matrix.stdBasis_eq_single]
    rfl
  have h2 : w = 0 := TensorProduct.map_injective_of_flat_flat
    (j : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] A) LinearMap.id hj Function.injective_id
    (h1.trans (map_zero _).symm)
  have h3 : c = 0 := TensorProduct.sum_tmul_basis_left_eq_zero _ c h2
  ext k l
  exact DFunLike.congr_fun h3 (k, l)

/-- **C*-norms on the matrix part**: [two C*-norms on A ⊗ D](hyp:hp,hq) [agree on the span of the
tensors j(m) ⊗ d](goal) for [a copy j of a full matrix algebra](hyp:hj). -/
theorem IsCStarTensorNorm.eq_on_matrix {p q : RingNorm (A ⊗[ℂ] D)} (hp : IsCStarTensorNorm p)
    (hq : IsCStarTensorNorm q) {j : Matrix (Fin n) (Fin n) ℂ →⋆ₙₐ[ℂ] A} (hj : Function.Injective j)
    (m : CStarMatrix (Fin n) (Fin n) D) : p (matrixTensorMap j m) = q (matrixTensorMap j m) := by
  let _ := CStarAlgebra.spectralOrder D
  let _ := CStarAlgebra.spectralOrderedRing D
  have h1 {p : RingNorm (A ⊗[ℂ] D)} (hp : IsCStarTensorNorm p) :
      p (matrixTensorMap j m) = ‖m‖ := by
    let p' : RingSeminorm (CStarMatrix (Fin n) (Fin n) D) :=
      { toFun := fun m ↦ p (matrixTensorMap j m)
        map_zero' := by rw [map_zero, map_zero]
        add_le' := fun x y ↦ by
          rw [map_add]
          exact map_add_le_add p _ _
        neg' := fun x ↦ by rw [map_neg, map_neg_eq_map]
        mul_le' := fun x y ↦ by
          rw [matrixTensorMap_mul]
          exact map_mul_le_mul p _ _ }
    have hp' : IsCStarSeminorm p' := by
      refine ⟨fun c x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
      · change p (matrixTensorMap j (c • x)) = ‖c‖ * p (matrixTensorMap j x)
        rw [map_smul, hp.1]
      · change p (matrixTensorMap j (star x)) = p (matrixTensorMap j x)
        rw [matrixTensorMap_star, hp.2.1]
      · change p (matrixTensorMap j (star x * x)) =
          p (matrixTensorMap j x) * p (matrixTensorMap j x)
        rw [matrixTensorMap_mul, matrixTensorMap_star, hp.2.2]
    exact hp'.eq_norm (fun x hx ↦ matrixTensorMap_injective hj
      ((p.eq_zero_of_map_eq_zero' _ hx).trans (map_zero _).symm)) m
  rw [h1 hp, h1 hq]

/-- [A tensor j(m) ⊗ d](goal) is in the range of the map from matrices over D. -/
lemma tmul_eq_matrixTensorMap (j : Matrix (Fin n) (Fin n) ℂ →⋆ₙₐ[ℂ] A)
    (m : Matrix (Fin n) (Fin n) ℂ) (d : D) :
    j m ⊗ₜ[ℂ] d = matrixTensorMap j (CStarMatrix.ofMatrix fun k l ↦ m k l • d) := by
  rw [matrixTensorMap_apply]
  conv_lhs => rw [Matrix.matrix_eq_sum_single m]
  simp only [map_sum, TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  change j (Matrix.single k l (m k l)) ⊗ₜ[ℂ] d = j (Matrix.single k l 1) ⊗ₜ[ℂ] (m k l • d)
  rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', ← map_smul, Matrix.smul_single,
    smul_eq_mul, mul_one]

/-- **Nuclearity by approximation with matrix algebras**: let [any finitely many elements of A be
approximated by elements of a copy of a full matrix algebra in A](hyp:h). Then [the C*-norm on
A ⊗ D is unique for each C*-algebra D](goal). -/
theorem hasUniqueCStarTensorNorm_of_matrix_approximation (A : Type u) [NonUnitalCStarAlgebra A]
    (h : ∀ (F : Finset A) (δ : ℝ), 0 < δ → ∃ (n : ℕ) (j : Matrix (Fin n) (Fin n) ℂ →⋆ₙₐ[ℂ] A),
      Function.Injective j ∧ ∀ a ∈ F, ∃ m, ‖a - j m‖ ≤ δ) :
    HasUniqueCStarTensorNorm.{u, v} A := by
  classical
  intro D _
  refine ⟨leastTensorNorm A D, isCStarTensorNorm_leastTensorNorm, fun p hp ↦ ?_⟩
  let q := leastTensorNorm A D
  have hq : IsCStarTensorNorm q := isCStarTensorNorm_leastTensorNorm
  refine RingNorm.ext fun z ↦ ?_
  change p z = q z
  refine le_antisymm ?_ (isLeast_leastTensorNorm.2 p hp z)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨F, hF⟩ := TensorProduct.exists_finset z
  let N : ℝ := ∑ i ∈ F, ‖i.2‖
  have hN : 0 ≤ N := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
  let δ : ℝ := ε / (2 * (N + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨n, j, hj, happ⟩ := h (F.image Prod.fst) δ hδ
  choose! m hm using happ
  let x : A ⊗[ℂ] D := ∑ i ∈ F, j (m i.1) ⊗ₜ[ℂ] i.2
  have h1 {r : RingNorm (A ⊗[ℂ] D)} (hr : IsCStarTensorNorm r) : r (z - x) ≤ ε / 2 := by
    have h2 : z - x = ∑ i ∈ F, (i.1 - j (m i.1)) ⊗ₜ[ℂ] i.2 := by
      simp only [TensorProduct.sub_tmul, Finset.sum_sub_distrib]
      exact congrArg (· - x) hF
    rw [h2]
    calc r (∑ i ∈ F, (i.1 - j (m i.1)) ⊗ₜ[ℂ] i.2) ≤ ∑ i ∈ F, r ((i.1 - j (m i.1)) ⊗ₜ[ℂ] i.2) :=
          Finset.le_sum_of_subadditive r (map_zero r).le (map_add_le_add r) _ _
      _ ≤ ∑ i ∈ F, δ * ‖i.2‖ := Finset.sum_le_sum fun i hi ↦
          (hr.isCStarSeminorm.tmul_le _ _).trans (mul_le_mul_of_nonneg_right
            (hm _ (Finset.mem_image_of_mem _ hi)) (norm_nonneg _))
      _ = ε / 2 * (N / (N + 1)) := by
          rw [← Finset.mul_sum]
          change ε / (2 * (N + 1)) * N = _
          field_simp
      _ ≤ ε / 2 * 1 := mul_le_mul_of_nonneg_left
          ((div_le_one (by positivity)).mpr (by linarith)) (half_pos hε).le
      _ = ε / 2 := mul_one _
  have h2 : p x = q x := by
    have h3 : x = matrixTensorMap j
        (∑ i ∈ F, CStarMatrix.ofMatrix fun k l ↦ m i.1 k l • i.2) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ tmul_eq_matrixTensorMap j _ _
    rw [h3]
    exact hp.eq_on_matrix hq hj _
  calc p z = p (x + (z - x)) := by rw [add_sub_cancel]
    _ ≤ p x + p (z - x) := map_add_le_add p _ _
    _ ≤ q x + ε / 2 := add_le_add h2.le (h1 hp)
    _ = q (z - (z - x)) + ε / 2 := by rw [sub_sub_cancel]
    _ ≤ q z + q (z - x) + ε / 2 := by
        gcongr
        exact map_sub_le_add q _ _
    _ ≤ q z + ε / 2 + ε / 2 := by
        gcongr
        exact h1 hq
    _ = q z + ε := by ring

end Toolkit.Foundations.Operator.Nuclearity
