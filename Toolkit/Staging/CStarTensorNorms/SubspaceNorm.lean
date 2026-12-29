module

public import Toolkit.Staging.CStarTensorNorms.Commutative
public import Toolkit.Staging.CStarTensorNorms.Exactness

/-!
# Comparison of C*-seminorms on parts of a tensor product

Let p and q be C*-seminorms on an involutive algebra. If q ≤ C p on a *-subalgebra, for a constant
C, then q ≤ p there: apply the inequality to the powers of x* x. The same holds if the constants
grow only polynomially with the powers. For a subspace N of a C*-algebra B, the file also introduces
the subspace N ⊗ D of the algebraic tensor product B ⊗ D, and shows that q ≤ p on N ⊗ D implies q ≤
p on the tensor product with the closure of N. -/

@[expose] public section

noncomputable section

namespace Toolkit.Foundations.Operator.Nuclearity

open scoped TensorProduct CStarAlgebra

section Powers

variable {R : Type*} [NonUnitalRing R] [Module ℂ R] [StarRing R]

/-- The elements (z* z)^(2^k). -/
def squarePowers (z : R) : ℕ → R
  | 0 => star z * z
  | k + 1 => squarePowers z k * squarePowers z k

omit [Module ℂ R] in
lemma star_squarePowers (z : R) (k : ℕ) : star (squarePowers z k) = squarePowers z k := by
  induction k with
  | zero => rw [squarePowers, star_mul, star_star]
  | succ k ih => rw [squarePowers, star_mul, ih]

/-- [The value of a C*-seminorm](hyp:hp) at (z* z)^(2^k) is [the power of its value at z](goal). -/
lemma _root_.Toolkit.Foundations.Operator.IsCStarSeminorm.apply_squarePowers {p : RingSeminorm R}
    (hp : IsCStarSeminorm p) (z : R) (k : ℕ) : p (squarePowers z k) = p z ^ 2 ^ (k + 1) := by
  induction k with
  | zero => exact (hp.map_star_mul_self z).trans (by rw [zero_add, pow_one, sq])
  | succ k ih =>
    have h1 : squarePowers z (k + 1) = star (squarePowers z k) * squarePowers z k := by
      rw [star_squarePowers]
      rfl
    rw [h1, hp.map_star_mul_self, ih, ← sq, ← pow_mul, ← pow_succ]

variable {p q : RingSeminorm R}

/-- If [the values of a C*-seminorm q at the powers (z* z)^(2^k) are bounded by those of a
C*-seminorm p with a factor that grows linearly with the exponent](hyp:h), then [q(z) ≤ p(z)](goal).
-/
theorem _root_.Toolkit.Foundations.Operator.IsCStarSeminorm.le_of_growth (hp : IsCStarSeminorm p)
    (hq : IsCStarSeminorm q) {z : R} {C : ℝ}
    (h : ∀ k, q (squarePowers z k) ≤ C * ((2 ^ (k + 1) : ℕ) + 1) * p (squarePowers z k)) :
    q z ≤ p z := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt C (one_lt_two : (1 : ℝ) < 2)
  refine le_of_pow_le_polynomial_mul (apply_nonneg p z) (m + 1) fun k ↦ ?_
  rw [← hq.apply_squarePowers, ← hp.apply_squarePowers]
  refine (h k).trans (mul_le_mul_of_nonneg_right ?_ (apply_nonneg p _))
  rw [pow_succ]
  have h1 : (1 : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
  have h2 : (2 : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) + 1 := by linear_combination h1
  exact mul_le_mul_of_nonneg_right (hm.le.trans (pow_le_pow_left₀ zero_le_two h2 m))
    (by positivity)

/-- **Comparison of C*-seminorms**: if [a set is closed under products and
adjoints](hyp:hmul,hstar) and [q ≤ C p on this set, for a constant C](hyp:h), then [q ≤ p on this
set](goal). -/
theorem _root_.Toolkit.Foundations.Operator.IsCStarSeminorm.le_of_le_mul (hp : IsCStarSeminorm p)
    (hq : IsCStarSeminorm q) {s : Set R} (hmul : ∀ x ∈ s, ∀ y ∈ s, x * y ∈ s)
    (hstar : ∀ x ∈ s, star x ∈ s) {C : ℝ} (h : ∀ x ∈ s, q x ≤ C * p x) {z : R} (hz : z ∈ s) :
    q z ≤ p z := by
  have h1 (k : ℕ) : squarePowers z k ∈ s := by
    induction k with
    | zero => exact hmul _ (hstar z hz) z hz
    | succ k ih => exact hmul _ ih _ ih
  refine hp.le_of_growth hq (C := |C|) fun k ↦ (h _ (h1 k)).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (apply_nonneg p _)
  have h2 : (0 : ℝ) ≤ (2 ^ (k + 1) : ℕ) := by positivity
  nlinarith [le_abs_self C, abs_nonneg C]

end Powers

section Subspace

variable {B D : Type*} [CStarAlgebra B] [NonUnitalCStarAlgebra D]

variable (D) in
/-- The subspace N ⊗ D of B ⊗ D, for a subspace N of B. -/
def tensorSubspace (N : Submodule ℂ B) : Submodule ℂ (B ⊗[ℂ] D) :=
  Submodule.map₂ (TensorProduct.mk ℂ B D) N ⊤

variable {N N₁ N₂ N₃ : Submodule ℂ B}

lemma tmul_mem_tensorSubspace {b : B} (hb : b ∈ N) (d : D) : b ⊗ₜ[ℂ] d ∈ tensorSubspace D N :=
  Submodule.apply_mem_map₂ _ hb Submodule.mem_top

lemma tensorSubspace_le {U : Submodule ℂ (B ⊗[ℂ] D)} (h : ∀ b ∈ N, ∀ d : D, b ⊗ₜ[ℂ] d ∈ U) :
    tensorSubspace D N ≤ U :=
  Submodule.map₂_le.mpr fun b hb d _ ↦ h b hb d

lemma tensorSubspace_mono (h : N₁ ≤ N₂) : tensorSubspace D N₁ ≤ tensorSubspace D N₂ :=
  tensorSubspace_le fun _ hb d ↦ tmul_mem_tensorSubspace (h hb) d

lemma mem_tensorSubspace_top (z : B ⊗[ℂ] D) : z ∈ tensorSubspace D (⊤ : Submodule ℂ B) := by
  induction z with
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem hx hy
  | tmul b d => exact tmul_mem_tensorSubspace Submodule.mem_top d

/-- [A linear map of B](hyp:f) which [maps N into N'](hyp:h) maps [N ⊗ D into N' ⊗ D](goal). -/
lemma rTensor_mem_tensorSubspace (f : B →ₗ[ℂ] B) (h : ∀ b ∈ N₁, f b ∈ N₂) {z : B ⊗[ℂ] D}
    (hz : z ∈ tensorSubspace D N₁) : LinearMap.rTensor D f z ∈ tensorSubspace D N₂ :=
  (tensorSubspace_le (U := (tensorSubspace D N₂).comap (LinearMap.rTensor D f))
    fun b hb d ↦ tmul_mem_tensorSubspace (h b hb) d) hz

/-- Two linear maps of B which agree on N agree on N ⊗ D. -/
lemma rTensor_congr {f g : B →ₗ[ℂ] B} (h : ∀ b ∈ N, f b = g b) {z : B ⊗[ℂ] D}
    (hz : z ∈ tensorSubspace D N) : LinearMap.rTensor D f z = LinearMap.rTensor D g z :=
  (tensorSubspace_le (U := LinearMap.eqLocus (LinearMap.rTensor D f) (LinearMap.rTensor D g))
    fun b hb d ↦ congrArg (· ⊗ₜ[ℂ] d) (h b hb)) hz

lemma mul_mem_tensorSubspace (h : ∀ a ∈ N₁, ∀ b ∈ N₂, a * b ∈ N₃) {x y : B ⊗[ℂ] D}
    (hx : x ∈ tensorSubspace D N₁) (hy : y ∈ tensorSubspace D N₂) :
    x * y ∈ tensorSubspace D N₃ := by
  refine (tensorSubspace_le (U := (tensorSubspace D N₃).comap (LinearMap.mulRight ℂ y))
    fun a ha d ↦ ?_) hx
  refine (tensorSubspace_le (U := (tensorSubspace D N₃).comap (LinearMap.mulLeft ℂ (a ⊗ₜ[ℂ] d)))
    fun b hb e ↦ ?_) hy
  change a ⊗ₜ[ℂ] d * b ⊗ₜ[ℂ] e ∈ tensorSubspace D N₃
  rw [Algebra.TensorProduct.tmul_mul_tmul]
  exact tmul_mem_tensorSubspace (h a ha b hb) (d * e)

lemma star_mem_tensorSubspace (h : ∀ a ∈ N₁, star a ∈ N₂) {x : B ⊗[ℂ] D}
    (hx : x ∈ tensorSubspace D N₁) : star x ∈ tensorSubspace D N₂ := by
  rw [tensorSubspace, Submodule.map₂_eq_span_image2] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, d, -, rfl⟩ := hx
    exact tmul_mem_tensorSubspace (h a ha) (star d)
  | zero => rw [star_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [star_add]; exact add_mem hx hy
  | smul c x _ hx => rw [star_smul]; exact Submodule.smul_mem _ _ hx

lemma mem_tensorSubspace_iSup {ι : Type*} [Nonempty ι] {N : ι → Submodule ℂ B}
    (hN : Directed (· ≤ ·) N) {z : B ⊗[ℂ] D} (hz : z ∈ tensorSubspace D (⨆ i, N i)) :
    ∃ i, z ∈ tensorSubspace D (N i) := by
  rw [tensorSubspace, Submodule.map₂_iSup_left] at hz
  exact (Submodule.mem_iSup_of_directed _ fun i j ↦ by
    obtain ⟨k, hi, hj⟩ := hN i j
    exact ⟨k, tensorSubspace_mono hi, tensorSubspace_mono hj⟩).mp hz

lemma exists_add_of_mem_tensorSubspace_sup {z : B ⊗[ℂ] D}
    (hz : z ∈ tensorSubspace D (N₁ ⊔ N₂)) :
    ∃ x ∈ tensorSubspace D N₁, ∃ y ∈ tensorSubspace D N₂, x + y = z := by
  rw [tensorSubspace, Submodule.map₂_sup_left] at hz
  exact Submodule.mem_sup.mp hz

/-! ### Multiplication by elements of B -/

lemma leftUnitizationAction_inr (a : B) (z : B ⊗[ℂ] D) :
    leftUnitizationAction B D a z = LinearMap.rTensor D (LinearMap.mulLeft ℂ a) z := by
  induction z with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul b d =>
    rw [leftUnitizationAction_tmul, unitizationAction_inr]
    rfl

lemma star_rTensor_mulRight (b : B) (z : B ⊗[ℂ] D) :
    star (LinearMap.rTensor D (LinearMap.mulRight ℂ b) z) =
      LinearMap.rTensor D (LinearMap.mulLeft ℂ (star b)) (star z) := by
  induction z with
  | zero => rw [map_zero, star_zero, map_zero]
  | add x y hx hy => rw [map_add, star_add, star_add, map_add, hx, hy]
  | tmul a d =>
    change (star (a * b)) ⊗ₜ[ℂ] star d = (star b * star a) ⊗ₜ[ℂ] star d
    rw [star_mul]

variable {p q : RingSeminorm (B ⊗[ℂ] D)}

lemma _root_.Toolkit.Foundations.Operator.IsCStarSeminorm.mulLeft_le (hp : IsCStarSeminorm p)
    (a : B) (z : B ⊗[ℂ] D) : p (LinearMap.rTensor D (LinearMap.mulLeft ℂ a) z) ≤ ‖a‖ * p z := by
  rw [← leftUnitizationAction_inr, ← Unitization.norm_inr (𝕜 := ℂ) a]
  exact hp.left_le _ z

lemma _root_.Toolkit.Foundations.Operator.IsCStarSeminorm.mulRight_le (hp : IsCStarSeminorm p)
    (b : B) (z : B ⊗[ℂ] D) : p (LinearMap.rTensor D (LinearMap.mulRight ℂ b) z) ≤ ‖b‖ * p z := by
  rw [← hp.map_star, star_rTensor_mulRight, ← hp.map_star z, ← norm_star b]
  exact hp.mulLeft_le _ _

/-- [Two-sided multiplication by contractions](hyp:ha,hb) does not increase [a
C*-seminorm](hyp:hp): [p((a ⊗ 1) z (b ⊗ 1)) ≤ p(z)](goal). -/
lemma _root_.Toolkit.Foundations.Operator.IsCStarSeminorm.mulLeftRight_le (hp : IsCStarSeminorm p)
    {a b : B} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (z : B ⊗[ℂ] D) :
    p (LinearMap.rTensor D (LinearMap.mulLeftRight ℂ (a, b)) z) ≤ p z := by
  have h1 : LinearMap.rTensor D (LinearMap.mulLeftRight ℂ (a, b)) z =
      LinearMap.rTensor D (LinearMap.mulRight ℂ b)
        (LinearMap.rTensor D (LinearMap.mulLeft ℂ a) z) := by
    rw [← LinearMap.rTensor_comp_apply]
    exact congrArg (fun f ↦ LinearMap.rTensor D f z) (LinearMap.ext fun x ↦ rfl)
  rw [h1]
  exact ((hp.mulRight_le b _).trans (mul_le_of_le_one_left (apply_nonneg p _) hb)).trans
    ((hp.mulLeft_le a z).trans (mul_le_of_le_one_left (apply_nonneg p _) ha))

/-! ### Closures -/

/-- The elements of [the tensor product with the closure of N](hyp:hz) are [limits of elements of
N ⊗ D](goal) for [two C*-seminorms](hyp:hp,hq). -/
lemma exists_mem_tensorSubspace_sub_lt (hp : IsCStarSeminorm p) (hq : IsCStarSeminorm q)
    {z : B ⊗[ℂ] D} (hz : z ∈ tensorSubspace D N.topologicalClosure) {ε : ℝ} (hε : 0 < ε) :
    ∃ z' ∈ tensorSubspace D N, p (z - z') < ε ∧ q (z - z') < ε := by
  rw [tensorSubspace, Submodule.map₂_eq_span_image2] at hz
  induction hz using Submodule.span_induction generalizing ε with
  | mem x hx =>
    obtain ⟨a, ha, d, -, rfl⟩ := hx
    have h1 : 0 < ε / (‖d‖ + 1) := by positivity
    obtain ⟨a', ha', h2⟩ := Metric.mem_closure_iff.mp
      (show a ∈ closure (N : Set B) from ha) _ h1
    rw [dist_eq_norm, lt_div_iff₀ (by positivity)] at h2
    have h3 : ‖a - a'‖ * ‖d‖ < ε := by nlinarith [norm_nonneg (a - a')]
    refine ⟨a' ⊗ₜ d, tmul_mem_tensorSubspace ha' d, ?_, ?_⟩
    · change p (a ⊗ₜ[ℂ] d - a' ⊗ₜ[ℂ] d) < ε
      rw [← TensorProduct.sub_tmul]
      exact (hp.tmul_le _ _).trans_lt h3
    · change q (a ⊗ₜ[ℂ] d - a' ⊗ₜ[ℂ] d) < ε
      rw [← TensorProduct.sub_tmul]
      exact (hq.tmul_le _ _).trans_lt h3
  | zero => exact ⟨0, zero_mem _, by rwa [sub_zero, map_zero], by rwa [sub_zero, map_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨x', hx', h1, h2⟩ := hx (half_pos hε)
    obtain ⟨y', hy', h3, h4⟩ := hy (half_pos hε)
    refine ⟨x' + y', add_mem hx' hy', ?_, ?_⟩
    · rw [add_sub_add_comm]
      exact (map_add_le_add p _ _).trans_lt (by linarith)
    · rw [add_sub_add_comm]
      exact (map_add_le_add q _ _).trans_lt (by linarith)
  | smul c x _ hx =>
    have h1 : 0 < ε / (‖c‖ + 1) := by positivity
    obtain ⟨x', hx', h2, h3⟩ := hx h1
    rw [lt_div_iff₀ (by positivity)] at h2 h3
    refine ⟨c • x', Submodule.smul_mem _ _ hx', ?_, ?_⟩
    · rw [← smul_sub, hp.map_smul]
      nlinarith [apply_nonneg p (x - x')]
    · rw [← smul_sub, hq.map_smul]
      nlinarith [apply_nonneg q (x - x')]

/-- If [q ≤ p on N ⊗ D](hyp:h), then [q ≤ p on the tensor product of the closure of N with D](goal).
-/
theorem le_on_tensorSubspace_closure (hp : IsCStarSeminorm p) (hq : IsCStarSeminorm q)
    (h : ∀ z ∈ tensorSubspace D N, q z ≤ p z) :
    ∀ z ∈ tensorSubspace D N.topologicalClosure, q z ≤ p z := by
  intro z hz
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨z', hz', h1, h2⟩ := exists_mem_tensorSubspace_sub_lt hp hq hz (half_pos hε)
  have h3 : q z ≤ q (z - z') + q z' := by
    have h4 := map_add_le_add q (z - z') z'
    rwa [sub_add_cancel] at h4
  have h5 : p z' ≤ p (z - z') + p z := by
    have h6 := map_sub_le_add p z (z - z')
    rw [sub_sub_cancel] at h6
    linarith
  linarith [h z' hz']

end Subspace

end Toolkit.Foundations.Operator.Nuclearity
