module

public import Papers.DixmierSpectra260926319v2.Certificate.CARPureStateNonsmooth
public import Papers.DixmierSpectra260926319v2.Certificate.PureStateOrbitPublishedResults
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Product states of the CAR algebra given by angles

A sequence x of real numbers determines the unit vectors (cos x n, sin x n) of ℂ², and the product
of their vector states is a pure state of the CAR algebra. If the differences of x and y are at most
one, the product states are equivalent if and only if x - y is square summable. This is the
reduction of the relation of ℓ² to the pure states of the CAR algebra.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open TopologicalSpace Filter Topology
open Toolkit.Tricks.Analysis.Normed Toolkit.Staging.GlimmTower
open scoped Matrix Matrix.Norms.L2Operator Kronecker

local notation "PureCAR" => {f : WeakDual ℂ CARAlgebra // IsPureState f}

noncomputable section

/-! ### Tensor products of matrices and vectors -/

/-- [The product of vectors of the stage n and of ℂ² at the stage n + 1](goal). -/
def stageTensor (n : ℕ) (a : Fin (2 ^ n) → ℂ) (b : Fin 2 → ℂ) : Fin (2 ^ (n + 1)) → ℂ :=
  fun k ↦ a ((carStepIndex n).symm k).1 * b ((carStepIndex n).symm k).2

/-- [The Kronecker product of matrices of the stage n and of order two at the stage n + 1](goal). -/
def stageKronecker (n : ℕ) (T : CARMatrix n) (P : Matrix (Fin 2) (Fin 2) ℂ) : CARMatrix (n + 1) :=
  Matrix.reindex (carStepIndex n) (carStepIndex n) (T ⊗ₖ P)

theorem stageTensor_apply (n : ℕ) (a : Fin (2 ^ n) → ℂ) (b : Fin 2 → ℂ) (i : Fin (2 ^ n))
    (j : Fin 2) : stageTensor n a b (carStepIndex n (i, j)) = a i * b j := by
  rw [stageTensor, Equiv.symm_apply_apply]

theorem stageKronecker_apply (n : ℕ) (T : CARMatrix n) (P : Matrix (Fin 2) (Fin 2) ℂ)
    (i k : Fin (2 ^ n)) (j l : Fin 2) :
    stageKronecker n T P (carStepIndex n (i, j)) (carStepIndex n (k, l)) = T i k * P j l := by
  rw [stageKronecker, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply, Matrix.kroneckerMap_apply]

theorem sum_stage {M : Type*} [AddCommMonoid M] (n : ℕ) (f : Fin (2 ^ (n + 1)) → M) :
    ∑ k, f k = ∑ i, ∑ j, f (carStepIndex n (i, j)) := by
  rw [← (carStepIndex n).sum_comp, Fintype.sum_prod_type]

theorem star_stageTensor_dotProduct (n : ℕ) (a a' : Fin (2 ^ n) → ℂ) (b b' : Fin 2 → ℂ) :
    star (stageTensor n a b) ⬝ᵥ stageTensor n a' b' = (star a ⬝ᵥ a') * (star b ⬝ᵥ b') := by
  simp only [dotProduct, sum_stage, Pi.star_apply, stageTensor_apply, star_mul',
    Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

theorem stageKronecker_mulVec (n : ℕ) (T : CARMatrix n) (P : Matrix (Fin 2) (Fin 2) ℂ)
    (a : Fin (2 ^ n) → ℂ) (b : Fin 2 → ℂ) :
    stageKronecker n T P *ᵥ stageTensor n a b = stageTensor n (T *ᵥ a) (P *ᵥ b) := by
  ext k
  obtain ⟨⟨i, j⟩, rfl⟩ := (carStepIndex n).surjective k
  simp only [Matrix.mulVec, dotProduct, sum_stage, stageTensor_apply, stageKronecker_apply,
    Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

theorem stageKronecker_mul (n : ℕ) (T T' : CARMatrix n) (P P' : Matrix (Fin 2) (Fin 2) ℂ) :
    stageKronecker n T P * stageKronecker n T' P' = stageKronecker n (T * T') (P * P') := by
  rw [stageKronecker, stageKronecker, stageKronecker, Matrix.mul_kronecker_mul]
  simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]

theorem star_stageKronecker (n : ℕ) (T : CARMatrix n) (P : Matrix (Fin 2) (Fin 2) ℂ) :
    star (stageKronecker n T P) = stageKronecker n (star T) (star P) := by
  simp only [stageKronecker, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
    Matrix.reindex_apply, Matrix.conjTranspose_submatrix]

theorem carMatrixStep_eq (n : ℕ) (T : CARMatrix n) : carMatrixStep n T = stageKronecker n T 1 := by
  ext i k
  obtain ⟨⟨i, j⟩, rfl⟩ := (carStepIndex n).surjective i
  obtain ⟨⟨k, l⟩, rfl⟩ := (carStepIndex n).surjective k
  rw [isStep_carMatrixStep, stageKronecker_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero]

/-! ### The vectors -/

/-- [The unit vector of an angle](goal). -/
def angleVector (t : ℝ) : Fin 2 → ℂ := ![(Real.cos t : ℂ), (Real.sin t : ℂ)]

theorem star_angleVector_dotProduct (s t : ℝ) :
    star (angleVector s) ⬝ᵥ angleVector t = (Real.cos (s - t) : ℂ) := by
  rw [Real.cos_sub]
  simp [angleVector, dotProduct, Fin.sum_univ_two, -Complex.ofReal_cos, -Complex.ofReal_sin]

/-- [The tensor product of the first n vectors of a sequence of angles](goal). -/
def productVector (x : ℕ → ℝ) : ∀ n : ℕ, Fin (2 ^ n) → ℂ
  | 0 => fun _ ↦ 1
  | n + 1 => stageTensor n (productVector x n) (angleVector (x n))

theorem star_productVector_dotProduct (x y : ℕ → ℝ) (n : ℕ) :
    star (productVector x n) ⬝ᵥ productVector y n =
      ((∏ k ∈ Finset.range n, Real.cos (x k - y k) : ℝ) : ℂ) := by
  induction n with
  | zero =>
    simp only [productVector, dotProduct, Pi.star_apply, star_one, mul_one, Finset.range_zero,
      Finset.prod_empty, Complex.ofReal_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      pow_zero, one_smul]
  | succ n ih =>
    rw [productVector, productVector, star_stageTensor_dotProduct, ih, star_angleVector_dotProduct,
      Finset.prod_range_succ, Complex.ofReal_mul]

theorem star_productVector_dotProduct_self (x : ℕ → ℝ) (n : ℕ) :
    star (productVector x n) ⬝ᵥ productVector x n = 1 := by
  rw [star_productVector_dotProduct]
  simp

theorem continuous_productVector (n : ℕ) : Continuous fun x : ℕ → ℝ ↦ productVector x n := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    refine continuous_pi fun k ↦ ?_
    refine ((continuous_apply _).comp ih).mul ?_
    generalize ((carStepIndex n).symm k).2 = j
    fin_cases j
    · exact Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_apply n))
    · exact Complex.continuous_ofReal.comp (Real.continuous_sin.comp (continuous_apply n))

/-- [The vector state of the first n vectors](goal). -/
def productForm (x : ℕ → ℝ) (n : ℕ) (M : CARMatrix n) : ℂ :=
  star (productVector x n) ⬝ᵥ M *ᵥ productVector x n

theorem productForm_stageKronecker (x : ℕ → ℝ) (n : ℕ) (T : CARMatrix n)
    (P : Matrix (Fin 2) (Fin 2) ℂ) :
    productForm x (n + 1) (stageKronecker n T P) =
      productForm x n T * (star (angleVector (x n)) ⬝ᵥ P *ᵥ angleVector (x n)) := by
  rw [productForm, productVector, stageKronecker_mulVec, star_stageTensor_dotProduct]
  rfl

theorem productForm_carStageMap (x : ℕ → ℝ) {n m : ℕ} (h : n ≤ m) (M : CARMatrix n) :
    productForm x m (carStageMap n m h M) = productForm x n M := by
  induction m, h using Nat.le_induction with
  | base => rw [carStageMap_self]; rfl
  | succ m h ih =>
    rw [carStageMap_succ h, StarAlgHom.comp_apply, carMatrixStep_eq, productForm_stageKronecker, ih,
      Matrix.one_mulVec, star_angleVector_dotProduct, sub_self, Real.cos_zero, Complex.ofReal_one,
      mul_one]

/-! ### The states -/

/-- [The projection onto the tensor product of the first n vectors](goal). -/
def productProjection (x : ℕ → ℝ) (n : ℕ) : CARAlgebra :=
  carInclusion n (Matrix.vecMulVec (productVector x n) (star (productVector x n)))

theorem star_productProjection (x : ℕ → ℝ) (n : ℕ) :
    star (productProjection x n) = productProjection x n := by
  rw [productProjection, ← map_star, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_vecMulVec,
    star_star]

/-- The compression of a matrix by the projection is a multiple of the projection. -/
theorem productProjection_mul_mul (x : ℕ → ℝ) (n : ℕ) (M : CARMatrix n) :
    productProjection x n * carInclusion n M * productProjection x n =
      productForm x n M • productProjection x n := by
  rw [productProjection, ← map_mul, ← map_mul, ← map_smul]
  congr 1
  rw [mul_assoc, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul_vecMulVec, productForm]
  ext i j
  simp only [Matrix.vecMulVec_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.dotProduct_mulVec]
  ring

theorem productForm_one (x : ℕ → ℝ) (n : ℕ) : productForm x n 1 = 1 := by
  rw [productForm, Matrix.one_mulVec, star_productVector_dotProduct_self]

theorem productProjection_mul_self (x : ℕ → ℝ) (n : ℕ) :
    productProjection x n * productProjection x n = productProjection x n := by
  have h := productProjection_mul_mul x n 1
  rwa [map_one, mul_one, productForm_one, one_smul] at h

theorem productForm_projection (x : ℕ → ℝ) (n : ℕ) :
    productForm x n (Matrix.vecMulVec (productVector x n) (star (productVector x n))) = 1 := by
  rw [productForm, Matrix.vecMulVec_mulVec, star_productVector_dotProduct_self]
  simp [star_productVector_dotProduct_self]

theorem norm_productProjection (x : ℕ → ℝ) (n : ℕ) : ‖productProjection x n‖ = 1 := by
  have h1 : ‖productProjection x n‖ * ‖productProjection x n‖ = ‖productProjection x n‖ := by
    rw [← CStarRing.norm_star_mul_self, star_productProjection, productProjection_mul_self]
  have h0 : ‖productProjection x n‖ ≠ 0 := by
    rw [norm_ne_zero_iff, productProjection]
    intro h
    have h2 := (carInclusion_isometry n).injective (h.trans (map_zero _).symm)
    have h3 := productForm_projection x n
    rw [h2, productForm, Matrix.zero_mulVec, dotProduct_zero] at h3
    exact zero_ne_one h3
  exact mul_right_cancel₀ h0 (h1.trans (one_mul _).symm)

theorem apply_carInclusion_of_productProjection {f : WeakDual ℂ CARAlgebra}
    (hf : f ∈ quasiStateSpace CARAlgebra) (x : ℕ → ℝ) (n : ℕ)
    (h : f (productProjection x n) = 1) (M : CARMatrix n) :
    f (carInclusion n M) = productForm x n M := by
  have h1 := quasiState_conj_eq hf (norm_productProjection x n).le h (carInclusion n M)
  rw [star_productProjection, productProjection_mul_mul, map_smul, h, smul_eq_mul, mul_one] at h1
  exact h1.symm

/-- [For every sequence of angles there is a pure state which is the product of the vector
states](goal). -/
theorem exists_productPureState (x : ℕ → ℝ) :
    ∃ f : PureCAR, ∀ (n : ℕ) (M : CARMatrix n), f.val (carInclusion n M) = productForm x n M := by
  obtain ⟨f, hf, h⟩ := exists_isPureState_forall_eq_one (productProjection x)
    (fun n => (norm_productProjection x n).le) fun N => by
      obtain ⟨f, hf, h⟩ :=
        exists_quasiState_apply_star_mul_self_eq_sq_norm (productProjection x N)
      rw [star_productProjection, productProjection_mul_self, norm_productProjection] at h
      have h1 : f (productProjection x N) = 1 := by rw [h]; norm_num
      refine ⟨f, hf, fun n hn => ?_⟩
      have h2 := DFunLike.congr_fun (carInclusion_comp hn.le)
        (Matrix.vecMulVec (productVector x n) (star (productVector x n)))
      rw [productProjection, ← h2, StarAlgHom.comp_apply,
        apply_carInclusion_of_productProjection hf x N h1, productForm_carStageMap,
        productForm_projection]
  exact ⟨⟨f, hf⟩, fun n M => apply_carInclusion_of_productProjection hf.2.1 x n (h n) M⟩

/-- [The product pure state of a sequence of angles](goal). -/
def productPureState (x : ℕ → ℝ) : PureCAR := (exists_productPureState x).choose

theorem productPureState_apply (x : ℕ → ℝ) (n : ℕ) (M : CARMatrix n) :
    (productPureState x).val (carInclusion n M) = productForm x n M :=
  (exists_productPureState x).choose_spec n M

/-- [The product state depends continuously on the angles](goal). -/
theorem continuous_productPureState : Continuous productPureState := by
  apply continuous_induced_rng.mpr
  apply WeakDual.continuous_of_continuous_eval
  intro a
  refine continuous_of_uniform_approx_of_continuous fun V hV => ?_
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_uniformity_dist.mp hV
  obtain ⟨n, M, hM⟩ := exists_norm_sub_carInclusion_lt a hε
  refine ⟨fun x => productForm x n M, ?_, fun x => hεV ?_⟩
  · have h1 := continuous_productVector n
    unfold productForm
    fun_prop
  change dist ((productPureState x).val a) _ < ε
  rw [dist_eq_norm]
  change ‖(productPureState x).val a - productForm x n M‖ < ε
  rw [← productPureState_apply x n M, ← map_sub]
  exact (norm_quasiState_apply_le _ (productPureState x).property.2.1 _).trans_lt hM

/-! ### Square summable differences -/

/-- The difference of two vector states is at most the norms of the sum and the difference of the
vectors. -/
theorem norm_productForm_sub_le (x y : ℕ → ℝ) (n : ℕ) (M : CARMatrix n) :
    ‖productForm x n M - productForm y n M‖ ≤
      2 * √(1 - (∏ k ∈ Finset.range n, Real.cos (x k - y k)) ^ 2) * ‖M‖ := by
  set c : ℝ := ∏ k ∈ Finset.range n, Real.cos (x k - y k) with hc
  let a : EuclideanSpace ℂ (Fin (2 ^ n)) := WithLp.toLp 2 (productVector x n)
  let b : EuclideanSpace ℂ (Fin (2 ^ n)) := WithLp.toLp 2 (productVector y n)
  have hin (u v : EuclideanSpace ℂ (Fin (2 ^ n))) :
      inner ℂ u v = star (WithLp.ofLp u) ⬝ᵥ WithLp.ofLp v := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have hab : inner ℂ a b = (c : ℂ) := (hin a b).trans (star_productVector_dotProduct x y n)
  have haa : ‖a‖ = 1 := by
    have h : inner ℂ a a = (1 : ℂ) := (hin a a).trans (star_productVector_dotProduct_self x n)
    have h2 : ‖a‖ ^ 2 = 1 := by
      rw [@norm_sq_eq_re_inner ℂ, h, RCLike.one_re]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg a) two_ne_zero).mp h2
  have hbb : ‖b‖ = 1 := by
    have h : inner ℂ b b = (1 : ℂ) := (hin b b).trans (star_productVector_dotProduct_self y n)
    have h2 : ‖b‖ ^ 2 = 1 := by
      rw [@norm_sq_eq_re_inner ℂ, h, RCLike.one_re]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg b) two_ne_zero).mp h2
  have hform (u v : EuclideanSpace ℂ (Fin (2 ^ n))) :
      ‖star (WithLp.ofLp u) ⬝ᵥ M *ᵥ WithLp.ofLp v‖ ≤ ‖M‖ * (‖u‖ * ‖v‖) := by
    have h : star (WithLp.ofLp u) ⬝ᵥ M *ᵥ WithLp.ofLp v =
        inner ℂ u (WithLp.toLp 2 (M *ᵥ WithLp.ofLp v)) :=
      (hin u (WithLp.toLp 2 (M *ᵥ WithLp.ofLp v))).symm
    rw [h]
    refine (norm_inner_le_norm _ _).trans ?_
    have h1 := Matrix.l2_opNorm_mulVec M v
    calc _ ≤ ‖u‖ * (‖M‖ * ‖v‖) := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = _ := by ring
  have hplus : ‖a + b‖ ^ 2 = 2 + 2 * c := by
    rw [@norm_add_sq ℂ, haa, hbb, hab]
    simp only [RCLike.re_to_complex, Complex.ofReal_re]
    ring
  have hminus : ‖a - b‖ ^ 2 = 2 - 2 * c := by
    rw [@norm_sub_sq ℂ, haa, hbb, hab]
    simp only [RCLike.re_to_complex, Complex.ofReal_re]
    ring
  have hprod : ‖a + b‖ * ‖a - b‖ = 2 * √(1 - c ^ 2) := by
    have h1 : (‖a + b‖ * ‖a - b‖) ^ 2 = 4 * (1 - c ^ 2) := by
      rw [mul_pow, hplus, hminus]; ring
    rw [← Real.sqrt_sq (mul_nonneg (norm_nonneg (a + b)) (norm_nonneg (a - b))), h1,
      Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hid : productForm x n M - productForm y n M =
      (1 / 2 : ℂ) * (star (WithLp.ofLp (a + b)) ⬝ᵥ M *ᵥ WithLp.ofLp (a - b) +
        star (WithLp.ofLp (a - b)) ⬝ᵥ M *ᵥ WithLp.ofLp (a + b)) := by
    simp only [productForm, a, b, WithLp.ofLp_add, WithLp.ofLp_sub, star_add, star_sub,
      Matrix.mulVec_add, Matrix.mulVec_sub, add_dotProduct, sub_dotProduct, dotProduct_add,
      dotProduct_sub]
    ring
  rw [hid, norm_mul]
  have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [h2]
  have h3 := norm_add_le (star (WithLp.ofLp (a + b)) ⬝ᵥ M *ᵥ WithLp.ofLp (a - b))
    (star (WithLp.ofLp (a - b)) ⬝ᵥ M *ᵥ WithLp.ofLp (a + b))
  have h4 := hform (a + b) (a - b)
  have h5 := hform (a - b) (a + b)
  rw [hprod] at h4
  rw [mul_comm ‖a - b‖, hprod] at h5
  linarith

/-- The inequality of Weierstrass for finite products. -/
theorem one_sub_sum_le_prod_one_sub (a : ℕ → ℝ) (h0 : ∀ k, 0 ≤ a k) (h1 : ∀ k, a k ≤ 1) (n : ℕ) :
    1 - ∑ k ∈ Finset.range n, a k ≤ ∏ k ∈ Finset.range n, (1 - a k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have h2 : ∏ k ∈ Finset.range n, (1 - a k) ≤ 1 :=
      Finset.prod_le_one (fun k _ ↦ sub_nonneg.mpr (h1 k)) fun k _ ↦ by linarith [h0 k]
    nlinarith [h0 n, h1 n]

theorem cos_pos_of_abs_le_one {t : ℝ} (ht : |t| ≤ 1) : 0 < Real.cos t := by
  have h1 := Real.one_sub_sq_div_two_le_cos (x := t)
  have h2 : t ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one t).mpr ht
  linarith

/-- [If the differences are at most one](hyp:h1) and [square summable](hyp:h), [the products of
their cosines are bounded away from zero](goal). -/
theorem exists_le_prod_cos {d : ℕ → ℝ} (h1 : ∀ k, |d k| ≤ 1) (h : Summable fun k ↦ d k ^ 2) :
    ∃ c > 0, ∀ n, c ≤ ∏ k ∈ Finset.range n, Real.cos (d k) := by
  have hsq (k : ℕ) : d k ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr (h1 k)
  obtain ⟨N, hN⟩ : ∃ N, ∑' k, d (k + N) ^ 2 < 1 :=
    ((tendsto_sum_nat_add fun k ↦ d k ^ 2).eventually (gt_mem_nhds one_pos)).exists
  have hP : 0 < ∏ k ∈ Finset.range N, Real.cos (d k) :=
    Finset.prod_pos fun k _ ↦ cos_pos_of_abs_le_one (h1 k)
  refine ⟨(∏ k ∈ Finset.range N, Real.cos (d k)) * (1 / 2), by positivity, fun n ↦ ?_⟩
  have hanti : ∏ k ∈ Finset.range (N + n), Real.cos (d k) ≤
      ∏ k ∈ Finset.range n, Real.cos (d k) := by
    rw [add_comm N n, Finset.prod_range_add]
    refine mul_le_of_le_one_right
      (Finset.prod_nonneg fun k _ ↦ (cos_pos_of_abs_le_one (h1 k)).le) ?_
    exact Finset.prod_le_one (fun k _ ↦ (cos_pos_of_abs_le_one (h1 _)).le)
      fun k _ ↦ Real.cos_le_one _
  refine le_trans ?_ hanti
  rw [Finset.prod_range_add]
  refine mul_le_mul_of_nonneg_left ?_ hP.le
  have h2 := one_sub_sum_le_prod_one_sub (fun k ↦ d (N + k) ^ 2 / 2) (fun k ↦ by positivity)
    (fun k ↦ by linarith [hsq (N + k)]) n
  have h3 : ∑ k ∈ Finset.range n, d (N + k) ^ 2 / 2 ≤ 1 / 2 := by
    rw [← Finset.sum_div]
    have h4 : ∑ k ∈ Finset.range n, d (N + k) ^ 2 ≤ ∑' k, d (k + N) ^ 2 := by
      have h5 : Summable fun k ↦ d (k + N) ^ 2 := (summable_nat_add_iff N).mpr h
      simp_rw [add_comm N]
      exact h5.sum_le_tsum _ fun k _ ↦ sq_nonneg _
    linarith
  calc (1 / 2 : ℝ) ≤ 1 - ∑ k ∈ Finset.range n, d (N + k) ^ 2 / 2 := by linarith
    _ ≤ ∏ k ∈ Finset.range n, (1 - d (N + k) ^ 2 / 2) := h2
    _ ≤ _ := Finset.prod_le_prod (fun k _ ↦ by linarith [hsq (N + k)])
      fun k _ ↦ Real.one_sub_sq_div_two_le_cos

/-- [Product states with square summable differences of the angles](hyp:h)
[are equivalent](goal). -/
theorem pureStateGNSEquivalent_of_summable {x y : ℕ → ℝ} (h1 : ∀ k, |x k - y k| ≤ 1)
    (h : Summable fun k ↦ (x k - y k) ^ 2) :
    pureStateGNSEquivalent (productPureState x) (productPureState y) := by
  obtain ⟨c, hc, hcos⟩ := exists_le_prod_cos h1 h
  refine glimmKadison_corollary_9_pure_state_norm_lt_two _ _ ?_
  have hc1 : c ≤ 1 := by simpa using hcos 0
  have hr : 2 * √(1 - c ^ 2) < 2 := by
    have h2 : √(1 - c ^ 2) < 1 := by
      rw [Real.sqrt_lt' one_pos]
      nlinarith
    linarith
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a ↦ ?_) hr
  have hclosed : IsClosed {a : CARAlgebra |
      ‖((productPureState x).val.toStrongDual - (productPureState y).val.toStrongDual) a‖ ≤
        2 * √(1 - c ^ 2) * ‖a‖} :=
    isClosed_le (ContinuousLinearMap.continuous _).norm (continuous_const.mul continuous_norm)
  refine hclosed.closure_subset_iff.mpr ?_ (dense_iUnion_carInclusion a)
  refine Set.iUnion_subset fun n => ?_
  rintro _ ⟨M, rfl⟩
  change ‖(productPureState x).val (carInclusion n M) -
    (productPureState y).val (carInclusion n M)‖ ≤ 2 * √(1 - c ^ 2) * ‖carInclusion n M‖
  rw [productPureState_apply, productPureState_apply,
    (carInclusion_isometry n).norm_map_of_map_zero (map_zero _) M]
  refine (norm_productForm_sub_le x y n M).trans ?_
  have h3 : c ^ 2 ≤ (∏ k ∈ Finset.range n, Real.cos (x k - y k)) ^ 2 :=
    pow_le_pow_left₀ hc.le (hcos n) 2
  gcongr

/-! ### Equivalent product states -/

/-- [The projection of ℂ² onto the vector of an angle](goal). -/
def angleProjection (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.vecMulVec (angleVector t) (star (angleVector t))

theorem star_angleProjection (t : ℝ) : star (angleProjection t) = angleProjection t := by
  rw [angleProjection, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_vecMulVec, star_star]

theorem angleProjection_mulVec (s t : ℝ) :
    angleProjection s *ᵥ angleVector t = (Real.cos (s - t) : ℂ) • angleVector s := by
  rw [angleProjection, Matrix.vecMulVec_mulVec, star_angleVector_dotProduct]
  ext i
  simp only [Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, smul_eq_mul]
  ring

theorem angleProjection_mul_self (t : ℝ) :
    angleProjection t * angleProjection t = angleProjection t := by
  nth_rw 2 [angleProjection]
  rw [Matrix.mul_vecMulVec, angleProjection_mulVec, sub_self, Real.cos_zero, Complex.ofReal_one,
    one_smul, angleProjection]

theorem angleProjection_form (s t : ℝ) :
    star (angleVector t) ⬝ᵥ angleProjection s *ᵥ angleVector t =
      ((Real.cos (s - t) ^ 2 : ℝ) : ℂ) := by
  rw [angleProjection_mulVec, dotProduct_smul, star_angleVector_dotProduct, smul_eq_mul,
    ← neg_sub s t, Real.cos_neg, sq, Complex.ofReal_mul]

/-- [The tensor product of a matrix of the stage N and of m further projections](goal). -/
def stageTail (x : ℕ → ℝ) (N : ℕ) (D : CARMatrix N) : ∀ m : ℕ, CARMatrix (N + m)
  | 0 => D
  | m + 1 => stageKronecker (N + m) (stageTail x N D m) (angleProjection (x (N + m)))

theorem carStageMap_add_succ (N m : ℕ) (D : CARMatrix N) :
    carStageMap N (N + (m + 1)) (Nat.le_add_right _ _) D =
      stageKronecker (N + m) (carStageMap N (N + m) (Nat.le_add_right _ _) D) 1 := by
  rw [← carMatrixStep_eq]
  exact DFunLike.congr_fun (carStageMap_succ (Nat.le_add_right N m)) D

theorem star_mul_stageTail_mul (x : ℕ → ℝ) (N : ℕ) (D : CARMatrix N) (m : ℕ) :
    star (carStageMap N (N + m) (Nat.le_add_right _ _) D) * stageTail x N 1 m *
      carStageMap N (N + m) (Nat.le_add_right _ _) D = stageTail x N (star D * D) m := by
  induction m with
  | zero =>
    change star (carStageMap N N le_rfl D) * (1 : CARMatrix N) * carStageMap N N le_rfl D = _
    rw [carStageMap_self, mul_one]
    rfl
  | succ m ih =>
    rw [carStageMap_add_succ, stageTail, stageTail, star_stageKronecker, stageKronecker_mul,
      stageKronecker_mul, ih, star_one, one_mul, mul_one]

theorem productForm_stageTail (x y : ℕ → ℝ) (N : ℕ) (D : CARMatrix N) (m : ℕ) :
    productForm y (N + m) (stageTail x N D m) = productForm y N D *
      ((∏ k ∈ Finset.range m, Real.cos (x (N + k) - y (N + k)) ^ 2 : ℝ) : ℂ) := by
  induction m with
  | zero => simp [stageTail]
  | succ m ih =>
    change productForm y (N + m + 1) (stageKronecker (N + m) _ _) = _
    rw [productForm_stageKronecker, ih, angleProjection_form, Finset.prod_range_succ,
      Complex.ofReal_mul, mul_assoc]

theorem star_mul_self_stageTail_one (x : ℕ → ℝ) (N m : ℕ) :
    star (stageTail x N 1 m) * stageTail x N 1 m = stageTail x N 1 m := by
  induction m with
  | zero => rw [stageTail, star_one, one_mul]
  | succ m ih =>
    rw [stageTail, star_stageKronecker, stageKronecker_mul, ih, star_angleProjection,
      angleProjection_mul_self]

theorem norm_stageTail_one_le (x : ℕ → ℝ) (N m : ℕ) : ‖stageTail x N 1 m‖ ≤ 1 := by
  have h : ‖stageTail x N 1 m‖ * ‖stageTail x N 1 m‖ = ‖stageTail x N 1 m‖ := by
    rw [← CStarRing.norm_star_mul_self, star_mul_self_stageTail_one]
  nlinarith [norm_nonneg (stageTail x N 1 m)]

/-- The values of a product state at the later projections of its own sequence are one. -/
theorem productForm_stageTail_one_self (x : ℕ → ℝ) (N m : ℕ) :
    productForm x (N + m) (stageTail x N 1 m) = 1 := by
  rw [productForm_stageTail, productForm_one]
  simp

/-- [The products of the squares of the cosines for equivalent product states](hyp:h)
[are bounded away from zero from some place on](goal). -/
theorem exists_le_prod_cos_sq {x y : ℕ → ℝ}
    (h : pureStateGNSEquivalent (productPureState x) (productPureState y)) :
    ∃ N, ∃ c > 0, ∀ m, c ≤ ∏ k ∈ Finset.range m, Real.cos (x (N + k) - y (N + k)) ^ 2 := by
  obtain ⟨c, hc⟩ := (pureStateGNSEquivalent_iff_exists_conj _ _).mp h
  let δ : ℝ := 1 / (2 * (‖c‖ + 1))
  have hδ : 0 < δ := by positivity
  have hδ1 : δ * (2 * (‖c‖ + 1)) = 1 := by
    rw [div_mul_cancel₀]; positivity
  have hδ2 : δ ≤ 1 / 2 := by nlinarith [mul_nonneg hδ.le (norm_nonneg c)]
  obtain ⟨N, D₀, hD₀⟩ := exists_norm_sub_carInclusion_lt c hδ
  refine ⟨N, δ / (‖c‖ + 1) ^ 2, by positivity, fun m ↦ ?_⟩
  set P : ℝ := ∏ k ∈ Finset.range m, Real.cos (x (N + k) - y (N + k)) ^ 2 with hP
  have hP0 : 0 ≤ P := Finset.prod_nonneg fun k _ ↦ sq_nonneg _
  let D : CARMatrix (N + m) := carStageMap N (N + m) (Nat.le_add_right _ _) D₀
  let Q : CARMatrix (N + m) := stageTail x N 1 m
  let d := carInclusion (N + m) D
  let q := carInclusion (N + m) Q
  have hd : d = carInclusion N D₀ :=
    DFunLike.congr_fun (carInclusion_comp (Nat.le_add_right N m)) D₀
  have hq : ‖q‖ ≤ 1 :=
    ((carInclusion_isometry (N + m)).norm_map_of_map_zero (map_zero _) Q).trans_le
      (norm_stageTail_one_le x N m)
  have h1 : (productPureState x).val q = 1 :=
    (productPureState_apply x (N + m) Q).trans (productForm_stageTail_one_self x N m)
  have hcd : ‖c - d‖ ≤ δ := by rw [hd]; exact hD₀.le
  have hdn : ‖d‖ ≤ ‖c‖ + δ := by
    rw [show d = c - (c - d) by abel]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl hcd)
  have h2 : ‖(productPureState y).val (star d * q * d)‖ ≤ (‖c‖ + δ) ^ 2 * P := by
    have h3 : star d * q * d = carInclusion (N + m) (stageTail x N (star D₀ * D₀) m) := by
      rw [← star_mul_stageTail_mul, map_mul, map_mul, map_star]
    have h4 : (productPureState y).val (star d * d) = productForm y N (star D₀ * D₀) := by
      rw [hd, ← map_star, ← map_mul, productPureState_apply]
    rw [h3, productPureState_apply, productForm_stageTail, ← h4, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hP0]
    refine mul_le_mul_of_nonneg_right ?_ hP0
    refine (norm_quasiState_apply_le _ (productPureState y).property.2.1 _).trans ?_
    rw [CStarRing.norm_star_mul_self, sq]
    exact mul_le_mul hdn hdn (norm_nonneg _) (by positivity)
  have h3 : (1 : ℝ) ≤ δ * ‖c‖ + (‖c‖ + δ) * δ + (‖c‖ + δ) ^ 2 * P := by
    have h4 : (1 : ℂ) = (productPureState y).val (star (c - d) * q * c + star d * q * (c - d)) +
        (productPureState y).val (star d * q * d) := by
      have h5 : star (c - d) * q * c + star d * q * (c - d) = star c * q * c - star d * q * d := by
        rw [star_sub]
        simp only [sub_mul, mul_sub]
        abel
      rw [h5, map_sub, ← hc, h1, sub_add_cancel]
    calc (1 : ℝ) = ‖(1 : ℂ)‖ := norm_one.symm
      _ ≤ ‖star (c - d) * q * c + star d * q * (c - d)‖ + (‖c‖ + δ) ^ 2 * P := by
          rw [h4]
          exact (norm_add_le _ _).trans (add_le_add
            (norm_quasiState_apply_le _ (productPureState y).property.2.1 _) h2)
      _ ≤ (‖star (c - d) * q * c‖ + ‖star d * q * (c - d)‖) + (‖c‖ + δ) ^ 2 * P :=
          add_le_add (norm_add_le _ _) le_rfl
      _ ≤ (δ * 1 * ‖c‖ + (‖c‖ + δ) * 1 * δ) + (‖c‖ + δ) ^ 2 * P := by
          refine add_le_add (add_le_add ?_ ?_) le_rfl
          · refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
              ((norm_mul_le _ _).trans ?_) (norm_nonneg _))
            rw [norm_star]
            exact mul_le_mul hcd hq (norm_nonneg _) hδ.le
          · refine (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans ?_) hcd
              (norm_nonneg _) (by positivity))
            rw [norm_star]
            exact mul_le_mul hdn hq (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have h4 : δ ≤ (‖c‖ + δ) ^ 2 * P := by nlinarith
  rw [div_le_iff₀ (by positivity), mul_comm]
  refine h4.trans (mul_le_mul_of_nonneg_right ?_ hP0)
  exact pow_le_pow_left₀ (by positivity) (by linarith) 2

/-- [If the differences are at most one](hyp:h1) and [the products of the squares of the cosines
are bounded away from zero](hyp:h), [the differences are square summable](goal). -/
theorem summable_sq_of_le_prod_cos_sq {d : ℕ → ℝ} (h1 : ∀ k, |d k| ≤ 1) {c : ℝ} (hc : 0 < c)
    (h : ∀ m, c ≤ ∏ k ∈ Finset.range m, Real.cos (d k) ^ 2) : Summable fun k ↦ d k ^ 2 := by
  refine summable_of_sum_range_le (c := (Real.pi / 2) ^ 2 * -Real.log c)
    (fun k ↦ sq_nonneg _) fun m ↦ ?_
  have h2 : c ≤ Real.exp (-∑ k ∈ Finset.range m, Real.sin (d k) ^ 2) := by
    refine (h m).trans ?_
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_le_prod (fun k _ ↦ sq_nonneg _) fun k _ ↦ ?_
    have h3 := Real.add_one_le_exp (-Real.sin (d k) ^ 2)
    have h4 := Real.sin_sq_add_cos_sq (d k)
    linarith
  have h3 : ∑ k ∈ Finset.range m, Real.sin (d k) ^ 2 ≤ -Real.log c := by
    have h4 := Real.log_le_log hc h2
    rw [Real.log_exp] at h4
    linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 (sq_nonneg _))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hpi := Real.pi_pos
  have h5 : |d k| ≤ Real.pi / 2 := (h1 k).trans (by linarith [Real.two_le_pi])
  have h6 := Real.mul_abs_le_abs_sin h5
  rw [← sq_abs (d k), ← sq_abs (Real.sin (d k)), ← mul_pow]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  calc |d k| = Real.pi / 2 * (2 / Real.pi * |d k|) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h6 (by positivity)

/-- [For sequences of angles with differences at most one](hyp:h1), [the product states are
equivalent if and only if the differences are square summable](goal). -/
theorem pureStateGNSEquivalent_productPureState_iff {x y : ℕ → ℝ} (h1 : ∀ k, |x k - y k| ≤ 1) :
    pureStateGNSEquivalent (productPureState x) (productPureState y) ↔
      Summable fun k ↦ (x k - y k) ^ 2 := by
  refine ⟨fun h ↦ ?_, pureStateGNSEquivalent_of_summable h1⟩
  obtain ⟨N, c, hc, hcos⟩ := exists_le_prod_cos_sq h
  rw [← summable_nat_add_iff N]
  simp_rw [add_comm _ N]
  exact summable_sq_of_le_prod_cos_sq (fun k ↦ h1 (N + k)) hc hcos

/-- [The relation of ℓ² on the Hilbert cube](goal): two sequences are equivalent if their difference
is square summable. -/
def ellTwoRelation (x y : ℕ → unitInterval) : Prop := Summable fun k ↦ ((x k : ℝ) - y k) ^ 2

/-- [The relation of ℓ² has a continuous reduction to the equivalence of the pure states of the CAR
algebra](goal). -/
theorem exists_continuous_reduction_ellTwoRelation_car :
    ∃ F : (ℕ → unitInterval) → PureCAR, Continuous F ∧
      ∀ x y, ellTwoRelation x y ↔ pureStateGNSEquivalent (F x) (F y) := by
  refine ⟨fun x ↦ productPureState fun k ↦ (x k : ℝ), continuous_productPureState.comp
    (continuous_pi fun k ↦ continuous_subtype_val.comp (continuous_apply k)), fun x y ↦ ?_⟩
  refine (pureStateGNSEquivalent_productPureState_iff fun k ↦ ?_).symm
  have hx := (x k).2
  have hy := (y k).2
  rw [abs_le]
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

end

end Papers.DixmierSpectra260926319v2.Certificate
