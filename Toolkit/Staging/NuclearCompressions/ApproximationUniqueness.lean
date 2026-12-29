module

public import Papers.PedersenFellMooreRanks.Helpers.UniversalCStarCompletion
public import Toolkit.Staging.CStarTensorNorms.PositiveFunctional
public import Toolkit.Staging.NuclearCompressions.CompletelyPositive
public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.NormAttainingState

/-!
# Approximation by matrix algebras and uniqueness of the C*-norm

A C*-algebra A with the completely positive approximation property has a unique C*-norm on its
tensor product with each C*-algebra D. Let p be a C*-norm on A ⊗ D. A positive functional F with
F(z* z) = p(z)² is the limit of its compositions with ψφ ⊗ id, where ψφ factors through a matrix
algebra. These compositions are positive, and are finite sums of products of functionals. So they
are bounded by the least C*-norm. -/

@[expose] public section

namespace Toolkit.Staging.NuclearCompressions

open Toolkit.Tricks.Analysis.Normed Toolkit.Foundations.Operator
  Toolkit.Foundations.Operator.Nuclearity Papers.PedersenFellMooreRanks
open scoped TensorProduct CStarAlgebra ComplexOrder

universe u v

variable {A : Type u} {D : Type v} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra D]

/-- [An algebraic tensor is a finite sum of elementary tensors](goal), indexed by numbers. -/
lemma exists_eq_sum_tmul (z : A ⊗[ℂ] D) :
    ∃ (n : ℕ) (a : Fin n → A) (d : Fin n → D), z = ∑ i, a i ⊗ₜ[ℂ] d i := by
  obtain ⟨F, hF⟩ := TensorProduct.exists_finset z
  refine ⟨F.card, fun i ↦ (F.equivFin.symm i).1.1, fun i ↦ (F.equivFin.symm i).1.2, ?_⟩
  rw [hF, ← Finset.sum_coe_sort F fun x ↦ x.1 ⊗ₜ[ℂ] x.2]
  exact (Equiv.sum_comp F.equivFin.symm fun x : F ↦ x.1.1 ⊗ₜ[ℂ] x.1.2).symm

/-- [Each C*-seminorm on A ⊗ D and each element z](hyp:hp,z) have [a positive functional which is
bounded by the seminorm p and takes the value p(z)² at z* z](goal). -/
theorem exists_positive_functional {p : RingSeminorm (A ⊗[ℂ] D)} (hp : IsCStarSeminorm p)
    (z : A ⊗[ℂ] D) : ∃ F : A ⊗[ℂ] D →ₗ[ℂ] ℂ, (∀ y, 0 ≤ F (star y * y)) ∧ (∀ y, ‖F y‖ ≤ p y) ∧
      F (star z * z) = ((p z ^ 2 : ℝ) : ℂ) := by
  let q : CanonicalCStarCompletion.Data (A ⊗[ℂ] D) :=
    { seminorm := Seminorm.of p (map_add_le_add p) hp.map_smul
      mul_le := map_mul_le_mul p
      star_eq := hp.map_star
      cstar := hp.map_star_mul_self }
  let π := CanonicalCStarCompletion.of q
  have hπ (y : A ⊗[ℂ] D) : ‖π y‖ = p y := CanonicalCStarCompletion.norm_of q y
  obtain ⟨f, hf, hfz⟩ := exists_quasiState_apply_star_mul_self_eq_sq_norm (π z)
  refine ⟨(weakDualLinear f).comp (π : A ⊗[ℂ] D →ₗ[ℂ] CanonicalCStarCompletion.Carrier q),
    fun y ↦ ?_, fun y ↦ ?_, ?_⟩
  · change 0 ≤ f (π (star y * y))
    rw [map_mul, map_star]
    exact Complex.nonneg_iff.mpr ⟨(hf.1 (π y)).1, (hf.1 (π y)).2.symm⟩
  · rw [← hπ y]
    exact norm_quasiState_apply_le f hf _
  · change f (π (star z * z)) = _
    rw [map_mul, map_star, hfz, hπ, Complex.ofReal_pow]

variable [PartialOrder A] [StarOrderedRing A]

/-- [The composition of a positive functional with S ⊗ id](goal) is positive if [S is a completely
positive map](hyp:S). -/
theorem positive_comp_rTensor (S : A →CP A) {F : A ⊗[ℂ] D →ₗ[ℂ] ℂ}
    (hpos : ∀ y, 0 ≤ F (star y * y)) (y : A ⊗[ℂ] D) :
    0 ≤ F (S.toLinearMap.rTensor D (star y * y)) := by
  obtain ⟨n, a, d, rfl⟩ := exists_eq_sum_tmul y
  have h1 := S.map_cstarMatrix_nonneg' n _ (row_nonneg a)
  obtain ⟨G, hG⟩ := exists_gram h1
  replace hG : ∀ i j, S.toLinearMap (star (a i) * a j) = ∑ r, star (G r i) * G r j := hG
  have h2 : S.toLinearMap.rTensor D (star (∑ i, a i ⊗ₜ[ℂ] d i) * ∑ i, a i ⊗ₜ[ℂ] d i) =
      ∑ r, star (∑ i, G r i ⊗ₜ[ℂ] d i) * ∑ i, G r i ⊗ₜ[ℂ] d i := by
    simp only [star_sum, TensorProduct.star_tmul, Finset.sum_mul_sum,
      Algebra.TensorProduct.tmul_mul_tmul, map_sum, LinearMap.rTensor_tmul, hG,
      TensorProduct.sum_tmul]
    symm
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
  rw [h2, map_sum]
  exact Finset.sum_nonneg fun r _ ↦ hpos _

/-- [A matrix is the combination of the matrix units with its entries as coefficients](goal). -/
lemma cstarMatrix_eq_sum_single {n : ℕ} (m : CStarMatrix (Fin n) (Fin n) ℂ) :
    m = ∑ s, ∑ t, m s t • CStarMatrix.ofMatrix (Matrix.single s t (1 : ℂ)) := by
  have h1 := Matrix.matrix_eq_sum_single (CStarMatrix.ofMatrix.symm m)
  have h2 (s t : Fin n) : m s t • CStarMatrix.ofMatrix (Matrix.single s t (1 : ℂ)) =
      CStarMatrix.ofMatrix (Matrix.single s t (m s t)) := by
    change CStarMatrix.ofMatrix (m s t • Matrix.single s t (1 : ℂ)) = _
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  simp only [h2]
  exact h1

/-- Let [a functional F on A ⊗ D be bounded by a C*-seminorm p](hyp:hp,hF), and let [φ and ψ be
completely positive maps through a matrix algebra, with φ contractive](hyp:φ,ψ,hφ). Then [the
composition of F with ψφ ⊗ id is bounded for each C*-norm q](goal). -/
theorem comp_rTensor_mem {p q : RingSeminorm (A ⊗[ℂ] D)} (hp : IsCStarSeminorm p)
    (hq : IsCStarSeminorm q) (hq0 : ∀ x, q x = 0 → x = 0) {F : A ⊗[ℂ] D →ₗ[ℂ] ℂ}
    (hF : ∀ y, ‖F y‖ ≤ p y) {n : ℕ} (φ : A →CP CStarMatrix (Fin n) (Fin n) ℂ)
    (ψ : CStarMatrix (Fin n) (Fin n) ℂ →CP A) (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) :
    F.comp ((cpComp ψ φ).toLinearMap.rTensor D) ∈ boundedFunctionals q := by
  -- The entries of φ.
  let f (s t : Fin n) : WeakDual ℂ A := StrongDual.toWeakDual (LinearMap.mkContinuous
    { toFun := fun a ↦ φ a s t
      map_add' := fun a b ↦ by rw [map_add]; rfl
      map_smul' := fun c a ↦ by rw [map_smul]; rfl } 1 fun a ↦ by
        rw [one_mul]
        exact (CStarMatrix.norm_entry_le_norm (M := φ a) (i := s) (j := t)).trans (hφ a))
  -- The slices of F.
  let e (s t : Fin n) : A := ψ (CStarMatrix.ofMatrix (Matrix.single s t (1 : ℂ)))
  let g (s t : Fin n) : WeakDual ℂ D := StrongDual.toWeakDual (LinearMap.mkContinuous
    (F.comp (TensorProduct.mk ℂ A D (e s t))) ‖e s t‖ fun d ↦ (hF _).trans (hp.tmul_le _ _))
  have h1 : F.comp ((cpComp ψ φ).toLinearMap.rTensor D) =
      ∑ s, ∑ t, functionalTensor (weakDualLinear (f s t)) (weakDualLinear (g s t)) := by
    refine TensorProduct.ext' fun a d ↦ ?_
    have h2 : ψ (φ a) = ∑ s, ∑ t, φ a s t • e s t := by
      conv_lhs => rw [cstarMatrix_eq_sum_single (φ a)]
      simp only [map_sum, map_smul, e]
    have h3 : F.comp ((cpComp ψ φ).toLinearMap.rTensor D) (a ⊗ₜ d) = F (ψ (φ a) ⊗ₜ d) := rfl
    rw [h3, h2]
    simp only [LinearMap.sum_apply, functionalTensor_tmul, TensorProduct.sum_tmul, map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← TensorProduct.smul_tmul', map_smul, smul_eq_mul, mul_comm]
    rfl
  rw [h1]
  exact Submodule.sum_mem _ fun s _ ↦ Submodule.sum_mem _ fun t _ ↦
    functionalTensor_mem hq hq0 _ _

/-- **Uniqueness of the C*-norm**: if [A has the completely positive approximation property](hyp:hA)
then [each C*-seminorm on A ⊗ D is at most each C*-norm on A ⊗ D](goal). -/
theorem le_of_completelyPositiveApproximation (hA : CompletelyPositiveApproximationProperty A)
    {p q : RingSeminorm (A ⊗[ℂ] D)} (hp : IsCStarSeminorm p) (hq : IsCStarSeminorm q)
    (hq0 : ∀ x, q x = 0 → x = 0) (z : A ⊗[ℂ] D) : p z ≤ q z := by
  classical
  obtain ⟨F, hpos, hF, hz⟩ := exists_positive_functional hp z
  obtain ⟨n, a, d, hw⟩ := exists_eq_sum_tmul (star z * z)
  suffices h : p z ^ 2 ≤ q z ^ 2 from (sq_le_sq₀ (apply_nonneg p z) (apply_nonneg q z)).mp h
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hR : 0 < ∑ i, ‖d i‖ + 1 := by positivity
  obtain ⟨m, φ, ψ, hφ, hψ, h1⟩ := hA (Finset.univ.image a) (ε / (∑ i, ‖d i‖ + 1)) (by positivity)
  have h2 : ‖F ((cpComp ψ φ).toLinearMap.rTensor D (star z * z))‖ ≤ q (star z * z) := by
    refine norm_le_of_positive (F := F.comp ((cpComp ψ φ).toLinearMap.rTensor D)) hq
      (fun y ↦ positive_comp_rTensor _ hpos y) (comp_rTensor_mem hp hq hq0 hF φ ψ hφ)
      (fun a d ↦ ?_) _
    change ‖F (ψ (φ a) ⊗ₜ d)‖ ≤ _
    refine (hF _).trans ((hp.tmul_le _ _).trans ?_)
    exact mul_le_mul_of_nonneg_right ((hψ _).trans (hφ a)) (norm_nonneg d)
  have h3 : ‖F ((cpComp ψ φ).toLinearMap.rTensor D (star z * z)) - F (star z * z)‖ ≤ ε := by
    rw [hw, map_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i, ‖F ((cpComp ψ φ).toLinearMap.rTensor D (a i ⊗ₜ d i)) - F (a i ⊗ₜ d i)‖
        ≤ ∑ i, ε / (∑ i, ‖d i‖ + 1) * ‖d i‖ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have h4 : F ((cpComp ψ φ).toLinearMap.rTensor D (a i ⊗ₜ d i)) - F (a i ⊗ₜ d i) =
              F ((ψ (φ (a i)) - a i) ⊗ₜ d i) := by
            rw [TensorProduct.sub_tmul, map_sub]
            rfl
          rw [h4]
          refine (hF _).trans ((hp.tmul_le _ _).trans ?_)
          exact mul_le_mul_of_nonneg_right
            (h1 _ (Finset.mem_image_of_mem a (Finset.mem_univ i))).le (norm_nonneg _)
      _ = ε / (∑ i, ‖d i‖ + 1) * ∑ i, ‖d i‖ := by rw [Finset.mul_sum]
      _ ≤ ε / (∑ i, ‖d i‖ + 1) * (∑ i, ‖d i‖ + 1) := by gcongr; linarith
      _ = ε := div_mul_cancel₀ _ hR.ne'
  have h5 : ‖F (star z * z)‖ = p z ^ 2 := by
    rw [hz, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  rw [hq.map_star_mul_self, ← sq] at h2
  rw [← h5]
  calc ‖F (star z * z)‖ = ‖F ((cpComp ψ φ).toLinearMap.rTensor D (star z * z)) -
        (F ((cpComp ψ φ).toLinearMap.rTensor D (star z * z)) - F (star z * z))‖ := by
          rw [sub_sub_cancel]
    _ ≤ q z ^ 2 + ε := (norm_sub_le _ _).trans (add_le_add h2 h3)

/-- [The completely positive approximation property](hyp:hA) implies [the uniqueness of the C*-norm
on each tensor product](goal). -/
theorem hasUniqueCStarTensorNorm_of_completelyPositiveApproximation
    (hA : CompletelyPositiveApproximationProperty A) : HasUniqueCStarTensorNorm.{u, v} A := by
  intro D _
  refine ⟨leastTensorNorm A D, isCStarTensorNorm_leastTensorNorm, fun p hp ↦ ?_⟩
  refine RingNorm.ext fun z ↦ le_antisymm ?_ (isLeast_leastTensorNorm.2 p hp z)
  exact le_of_completelyPositiveApproximation hA hp.isCStarSeminorm
    isLeast_leastTensorNorm.1.isCStarSeminorm (leastTensorNorm A D).eq_zero_of_map_eq_zero' z

end Toolkit.Staging.NuclearCompressions
