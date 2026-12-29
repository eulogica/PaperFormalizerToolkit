module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Toolkit.Staging.GlimmTower.Tower

/-!
# Elements acting on the columns of a tower as scalar matrices

An element b of the algebra acts on the columns u(t) c of a stage of Glimm's tower as a matrix x if
b u(t) c = ∑ x(s, t) u(s) c for all t. Such an element acts on the columns of the next stage as the
matrix x ⊗ 1, and the norm of x is at most the norm of b. Each matrix x comes from an element of
this kind, and the compression of an element by h = ∑ u(s) c² u(s)* is close to such an element. -/

@[expose] public section

namespace Toolkit.Staging.GlimmTower

open scoped Matrix.Norms.L2Operator

universe u

variable {A : Type u} [CStarAlgebra A] {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ]

/-- [The element b acts on the columns u(t) c as the matrix x](goal): [b u(t) c = ∑ x(s, t) u(s)
c](step:1). -/
def Acts (c : A) (u : ι → A) (b : A) (x : Matrix ι ι ℂ) : Prop :=
  ∀ t, b * (u t * c) = ∑ s, x s t • (u s * c)

variable {c : A} {u : ι → A}

omit [DecidableEq ι] in
lemma Acts.add {b b' : A} {x x' : Matrix ι ι ℂ} (h : Acts c u b x) (h' : Acts c u b' x') :
    Acts c u (b + b') (x + x') := fun t ↦ by
  rw [add_mul, h t, h' t, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [Matrix.add_apply, add_smul]

omit [DecidableEq ι] in
lemma Acts.smul {b : A} {x : Matrix ι ι ℂ} (h : Acts c u b x) (r : ℂ) :
    Acts c u (r • b) (r • x) := fun t ↦ by
  rw [smul_mul_assoc, h t, Finset.smul_sum]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [Matrix.smul_apply, smul_eq_mul, mul_smul]

omit [DecidableEq ι] in
lemma Acts.mul {b b' : A} {x x' : Matrix ι ι ℂ} (h : Acts c u b x) (h' : Acts c u b' x') :
    Acts c u (b * b') (x * x') := fun t ↦ by
  rw [mul_assoc, h' t, Finset.mul_sum]
  simp_rw [mul_smul_comm, h _, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Matrix.mul_apply, Finset.sum_smul]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [mul_comm]

lemma acts_one (c : A) (u : ι → A) : Acts c u 1 1 := fun t ↦ by
  rw [one_mul]
  simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

omit [DecidableEq ι] in
lemma acts_zero (c : A) (u : ι → A) : Acts c u 0 0 := fun t ↦ by
  simp only [zero_mul, Matrix.zero_apply, zero_smul, Finset.sum_const_zero]

/-- [For columns which are orthogonal with the same square c²](hyp:hc,ho), [the norm of a linear
combination is the product of the norm of c and the euclidean norm of the coefficients](goal). -/
lemma norm_sum_columns (hc : IsSelfAdjoint c)
    (ho : ∀ s t, c * (star (u s) * u t) * c = if s = t then c * c else 0)
    (z : EuclideanSpace ℂ ι) : ‖∑ t, z t • (u t * c)‖ = ‖z‖ * ‖c‖ := by
  have h1 : star (∑ t, z t • (u t * c)) * ∑ t, z t • (u t * c) =
      ((‖z‖ ^ 2 : ℝ) : ℂ) • (c * c) := by
    rw [star_sum, Finset.sum_mul]
    have h2 (s : ι) : star (z s • (u s * c)) * ∑ t, z t • (u t * c) =
        ((‖z s‖ ^ 2 : ℝ) : ℂ) • (c * c) := by
      rw [Finset.mul_sum]
      have h3 (t : ι) : star (z s • (u s * c)) * (z t • (u t * c)) =
          if s = t then ((‖z s‖ ^ 2 : ℝ) : ℂ) • (c * c) else 0 := by
        have h4 : star (u s * c) * (u t * c) = c * (star (u s) * u t) * c := by
          rw [star_mul, hc.star_eq]; simp only [mul_assoc]
        rw [star_smul, smul_mul_smul_comm, h4, ho]
        split_ifs with h5
        · subst h5
          congr 1
          rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
        · rw [smul_zero]
      simp_rw [h3]
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
    simp_rw [h2]
    rw [← Finset.sum_smul, EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
  have h2 : ‖∑ t, z t • (u t * c)‖ * ‖∑ t, z t • (u t * c)‖ = (‖z‖ * ‖c‖) * (‖z‖ * ‖c‖) := by
    have h3 : ‖c * c‖ = ‖c‖ * ‖c‖ := by
      conv_lhs => enter [1, 1]; rw [← hc.star_eq]
      exact CStarRing.norm_star_mul_self
    rw [← CStarRing.norm_star_mul_self, h1, norm_smul, h3, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    ring
  exact (mul_self_inj (norm_nonneg _) (by positivity)).mp h2

/-- [If an element b acts as the matrix x on columns which are orthogonal with the same nonzero
square](hyp:hc,h0,ho,h), then [the norm of x is at most the norm of b](goal). -/
lemma Acts.norm_le (hc : IsSelfAdjoint c) (h0 : c ≠ 0)
    (ho : ∀ s t, c * (star (u s) * u t) * c = if s = t then c * c else 0) {b : A}
    {x : Matrix ι ι ℂ} (h : Acts c u b x) : ‖x‖ ≤ ‖b‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg b) fun z ↦ ?_
  have h1 : b * ∑ t, z t • (u t * c) =
      ∑ s, (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) x z) s • (u s * c) := by
    rw [Finset.mul_sum]
    simp_rw [mul_smul_comm, h _, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Finset.sum_smul]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [mul_comm]
  have h2 := norm_mul_le b (∑ t, z t • (u t * c))
  rw [h1, norm_sum_columns hc ho, norm_sum_columns hc ho, ← mul_assoc] at h2
  exact le_of_mul_le_mul_right h2 (norm_pos_iff.mpr h0)

/-- [The element ∑ x(s, t) u(s) cᵏ⁺¹ u(t)*](goal) of [a matrix x](hyp:x). -/
noncomputable def lift (c : A) (u : ι → A) (k : ℕ) (x : Matrix ι ι ℂ) : A :=
  ∑ s, ∑ t, x s t • (u s * c ^ (k + 1) * star (u t))

omit [DecidableEq ι] in
lemma star_lift (hc : IsSelfAdjoint c) (k : ℕ) (x : Matrix ι ι ℂ) :
    star (lift c u k x) = lift c u k (star x) := by
  rw [lift, star_sum, lift, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [star_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [star_smul, star_mul, star_mul, star_star, star_pow, hc.star_eq, Matrix.star_apply]
  simp only [mul_assoc]

/-- [The element of a matrix x](hyp:x) acts [on the vectors u(t) w with c w = w](hyp:hw) [as the
matrix x](goal). -/
lemma lift_mul (ho : ∀ s t, c * (star (u s) * u t) * c = if s = t then c * c else 0) (k : ℕ)
    (x : Matrix ι ι ℂ) {w : A} (hw : c * w = w) (t : ι) :
    lift c u k x * (u t * w) = ∑ s, x s t • (u s * w) := by
  have hk (m : ℕ) : c ^ m * w = w := by
    induction m with
    | zero => rw [pow_zero, one_mul]
    | succ m ih => rw [pow_succ, mul_assoc, hw, ih]
  rw [lift, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_mul]
  have h1 (r : ι) : x s r • (u s * c ^ (k + 1) * star (u r)) * (u t * w) =
      if r = t then x s t • (u s * w) else 0 := by
    have h2 : u s * c ^ (k + 1) * star (u r) * (u t * w) =
        u s * (c ^ k * (c * (star (u r) * u t) * c * w)) := by
      conv_lhs => rw [← hw]
      rw [pow_succ]
      simp only [mul_assoc]
    rw [smul_mul_assoc, h2, ho]
    split_ifs with h3
    · rw [h3, mul_assoc c c w, hw, hw, hk]
    · rw [zero_mul, mul_zero, mul_zero, smul_zero]
  simp_rw [h1]
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]

section Step

variable {c' v : A} {u' : κ → A} (e : ι × Fin 2 ≃ κ)

/-- [The matrix y is x ⊗ 1](goal) with respect to [a bijection of the index sets](hyp:e). -/
def IsStep (x : Matrix ι ι ℂ) (y : Matrix κ κ ℂ) : Prop :=
  ∀ s i t j, y (e (s, i)) (e (t, j)) = if i = j then x s t else 0

variable {e}

omit [DecidableEq ι] [DecidableEq κ] in
lemma sum_step (hu : ∀ s j, u' (e (s, j)) = u s * if j = 0 then 1 else v) {x : Matrix ι ι ℂ}
    {y : Matrix κ κ ℂ} (hy : IsStep e x y) (t : ι) (j : Fin 2) :
    ∑ i, y i (e (t, j)) • (u' i * c') =
      ∑ s, x s t • (u s * ((if j = 0 then 1 else v) * c')) := by
  rw [← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp_rw [hy s _ t j, ite_smul, zero_smul]
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _), hu, mul_assoc]

lemma mul_step_column (hc : Under c c') (hv : Under c v) (j : Fin 2) :
    c * ((if j = 0 then 1 else v) * c') = (if j = 0 then 1 else v) * c' := by
  split_ifs
  · rw [one_mul, hc.1]
  · rw [← mul_assoc, hv.1]

omit [DecidableEq ι] [DecidableEq κ] in
/-- [An element which acts at one stage as the matrix x](hyp:h) [acts at the next stage as x ⊗
1](goal). -/
lemma Acts.step (hc : Under c c') (hv : Under c v)
    (hu : ∀ s j, u' (e (s, j)) = u s * if j = 0 then 1 else v) {b : A} {x : Matrix ι ι ℂ}
    (h : Acts c u b x) {y : Matrix κ κ ℂ} (hy : IsStep e x y) : Acts c' u' b y := fun i ↦ by
  obtain ⟨⟨t, j⟩, rfl⟩ := e.surjective i
  rw [sum_step hu hy, hu, mul_assoc (u t), ← mul_step_column hc hv j, ← mul_assoc (u t),
    ← mul_assoc b, h t, Finset.sum_mul]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [smul_mul_assoc, mul_assoc]

omit [DecidableEq κ] in
/-- [The element of a matrix x](hyp:x) [acts at the next stage as x ⊗ 1](goal). -/
lemma acts_lift (hc : Under c c') (hv : Under c v)
    (hu : ∀ s j, u' (e (s, j)) = u s * if j = 0 then 1 else v)
    (ho : ∀ s t, c * (star (u s) * u t) * c = if s = t then c * c else 0) (k : ℕ)
    {x : Matrix ι ι ℂ} {y : Matrix κ κ ℂ} (hy : IsStep e x y) :
    Acts c' u' (lift c u k x) y := fun i ↦ by
  obtain ⟨⟨t, j⟩, rfl⟩ := e.surjective i
  rw [sum_step hu hy, hu, mul_assoc (u t), lift_mul ho k x (mul_step_column hc hv j)]

end Step

/-- [For a self-adjoint contraction c and orthogonal columns with the square c²](hyp:hc,hc1,ho),
[the element h = ∑ u(s) c² u(s)* is a contraction](goal). -/
lemma norm_lift_one_le (hc : IsSelfAdjoint c) (hc1 : ‖c‖ ≤ 1)
    (ho : ∀ s t, c * (star (u s) * u t) * c = if s = t then c * c else 0) :
    ‖lift c u 1 (1 : Matrix ι ι ℂ)‖ ≤ 1 := by
  let _ := CStarAlgebra.spectralOrder A
  let _ := CStarAlgebra.spectralOrderedRing A
  let r : ι → A := fun s ↦ u s * c
  have hr (s : ι) : star (r s) = c * star (u s) := by rw [star_mul, hc.star_eq]
  have h1 : lift c u 1 (1 : Matrix ι ι ℂ) = ∑ s, r s * star (r s) := by
    rw [lift]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp_rw [Matrix.one_apply, ite_smul, one_smul, zero_smul]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _), hr]
    simp only [r, mul_assoc]
    rw [show (1 + 1 : ℕ) = 2 from rfl, sq]
    simp only [mul_assoc]
  set h : A := lift c u 1 (1 : Matrix ι ι ℂ) with hh
  have hpos : 0 ≤ h := by
    rw [h1]
    exact Finset.sum_nonneg fun s _ ↦ mul_star_self_nonneg _
  have hcc : c * c ≤ 1 := by
    have h2 : 0 ≤ c * c := by
      conv_rhs => enter [1]; rw [← hc.star_eq]
      exact star_mul_self_nonneg c
    rw [← CStarAlgebra.norm_le_one_iff_of_nonneg _ h2]
    exact (norm_mul_le _ _).trans (mul_le_one₀ hc1 (norm_nonneg _) hc1)
  have h2 : h * h ≤ h := by
    have h3 : h * h = ∑ s, r s * (c * c) * star (r s) := by
      rw [h1, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.mul_sum]
      have h4 (t : ι) : r s * star (r s) * (r t * star (r t)) =
          if s = t then r s * (c * c) * star (r s) else 0 := by
        have h5 : r s * star (r s) * (r t * star (r t)) =
            r s * (c * (star (u s) * u t) * c) * star (r t) := by
          rw [hr s]; simp only [r, mul_assoc]
        rw [h5, ho]
        split_ifs with h6
        · rw [h6]
        · rw [mul_zero, zero_mul]
      simp_rw [h4]
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
    rw [h3]
    conv_rhs => rw [h1]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    have h4 := star_right_conjugate_le_conjugate hcc (r s)
    rwa [mul_one] at h4
  have hsa : star h = h := hpos.isSelfAdjoint.star_eq
  have h3 : ‖h‖ * ‖h‖ ≤ ‖h‖ := by
    rw [← CStarRing.norm_star_mul_self, hsa]
    refine CStarAlgebra.norm_le_norm_of_nonneg_of_le ?_ h2
    conv_rhs => enter [1]; rw [← hsa]
    exact star_mul_self_nonneg h
  by_contra! h4
  nlinarith

/-- **Compression**: if [the elements c u(s)* a u(t) c are within ε of the multiples x(s, t)
c²](hyp:h), for [contractions u(s) and c](hyp:hu,hc1), then [the compression of a by h = ∑ u(s) c²
u(s)* is close to the element of the matrix x](goal). -/
lemma norm_compression_sub_le (hc1 : ‖c‖ ≤ 1) (hu : ∀ t, ‖u t‖ ≤ 1) {a : A} {x : Matrix ι ι ℂ}
    {ε : ℝ} (h : ∀ s t, ‖c * (star (u s) * a * u t) * c - x s t • (c * c)‖ ≤ ε) :
    ‖lift c u 1 (1 : Matrix ι ι ℂ) * a * lift c u 1 (1 : Matrix ι ι ℂ) - lift c u 3 x‖ ≤
      (Fintype.card ι : ℝ) * (Fintype.card ι * ε) := by
  have h1 : lift c u 1 (1 : Matrix ι ι ℂ) = ∑ s, u s * c * (c * star (u s)) := by
    rw [lift]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp_rw [Matrix.one_apply, ite_smul, one_smul, zero_smul]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _), show (1 + 1 : ℕ) = 2 from rfl, sq]
    simp only [mul_assoc]
  have h2 : lift c u 1 (1 : Matrix ι ι ℂ) * a * lift c u 1 (1 : Matrix ι ι ℂ) - lift c u 3 x =
      ∑ s, ∑ t, u s * c * (c * (star (u s) * a * u t) * c - x s t • (c * c)) *
        (c * star (u t)) := by
    rw [h1, lift, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [show (3 + 1 : ℕ) = 4 from rfl, show c ^ 4 = c * c * (c * c) by
      simp only [pow_succ, pow_zero, one_mul, mul_assoc]]
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
  rw [h2]
  have h3 (s t : ι) : ‖u s * c * (c * (star (u s) * a * u t) * c - x s t • (c * c)) *
      (c * star (u t))‖ ≤ ε := by
    have h4 : ‖u s * c‖ ≤ 1 := (norm_mul_le _ _).trans (mul_le_one₀ (hu s) (norm_nonneg _) hc1)
    have h5 : ‖c * star (u t)‖ ≤ 1 :=
      (norm_mul_le _ _).trans (mul_le_one₀ hc1 (norm_nonneg _) (by rw [norm_star]; exact hu t))
    have h6 := h s t
    set T := c * (star (u s) * a * u t) * c - x s t • (c * c)
    calc _ ≤ ‖u s * c‖ * ‖T‖ * ‖c * star (u t)‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * ‖T‖ * 1 := by gcongr
      _ = ‖T‖ := by ring
      _ ≤ ε := h6
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (Fintype.card ι * ε)
    fun s _ ↦ ?_).trans_eq (by rw [Finset.card_univ, nsmul_eq_mul]))
  exact (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ ε fun t _ ↦ h3 s t).trans_eq
    (by rw [Finset.card_univ, nsmul_eq_mul]))

end Toolkit.Staging.GlimmTower
