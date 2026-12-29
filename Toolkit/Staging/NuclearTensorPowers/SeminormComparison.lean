module

public import Mathlib.Analysis.Normed.Operator.Extend
public import Toolkit.Staging.NuclearCompressions.ApproximationUniqueness
public import Toolkit.Staging.NuclearTensorPowers.CentralSimple

/-!
# Seminorms on the products with a commuting nuclear algebra

Let N be a simple unital C*-algebra with the completely positive approximation property that acts on
an involutive algebra R by left multipliers, and let S be a *-subalgebra of R that commutes with N.
If two C*-seminorms on R satisfy q ≤ p on S, then q ≤ p on the span of the products n x with n in N
and x in S.

Let W be the completion of S for p. Both seminorms extend to C*-seminorms on N ⊗ W, and the one of
p is a norm because N is simple. So the inequality follows from the uniqueness of the C*-norm on
N ⊗ W. The lemma contains the simplicity of the spatial tensor product of simple C*-algebras of
which one is nuclear, and the stability of exactness under tensor products with nuclear algebras. -/

@[expose] public section

noncomputable section

namespace Toolkit.Staging.NuclearTensorPowers

open Toolkit.Foundations.Operator Toolkit.Foundations.Operator.Nuclearity
  Toolkit.Staging.NuclearCompressions Papers.PedersenFellMooreRanks
open scoped TensorProduct

variable {R : Type*} [NonUnitalRing R] [Module ℂ R] [StarRing R]
  {N : Type*} [CStarAlgebra N]

/-- [An action Φ of N by left multipliers on R](hyp:Φ) which commutes with [the elements of a
*-subalgebra S](hyp:S): [the operators commute with right multiplications](step:1), [they have
adjoints](step:2), and [the elements of S commute with N](step:3,4). -/
structure IsCommutingMultiplier (Φ : N →ₐ[ℂ] Module.End ℂ R) (S : NonUnitalStarSubalgebra ℂ R) :
    Prop where
  map_mul (n : N) (x y : R) : Φ n (x * y) = Φ n x * y
  star_mul (n : N) (x y : R) : star (Φ n x) * y = star x * Φ (star n) y
  comm (n : N) (x : R) (hx : x ∈ S) (y : R) : x * Φ n y = Φ n (x * y)
  map_star (n : N) (x : R) (hx : x ∈ S) : star (Φ n x) = Φ (star n) (star x)

/-- [The norm of the image under a *-homomorphism](goal), as a seminorm. -/
def normSeminorm {Q : Type*} [NonUnitalCStarAlgebra Q] (κ : R →⋆ₙₐ[ℂ] Q) : RingSeminorm R where
  toFun x := ‖κ x‖
  map_zero' := by rw [map_zero, norm_zero]
  add_le' x y := by
    rw [map_add]
    exact norm_add_le _ _
  neg' x := by rw [map_neg, norm_neg]
  mul_le' x y := by
    rw [map_mul]
    exact norm_mul_le _ _

lemma isCStarSeminorm_normSeminorm {Q : Type*} [NonUnitalCStarAlgebra Q] (κ : R →⋆ₙₐ[ℂ] Q) :
    IsCStarSeminorm (normSeminorm κ) where
  map_smul c x := by
    change ‖κ (c • x)‖ = ‖c‖ * ‖κ x‖
    rw [map_smul, norm_smul]
  map_star x := by
    change ‖κ (star x)‖ = ‖κ x‖
    rw [map_star, norm_star]
  map_star_mul_self x := by
    change ‖κ (star x * x)‖ = ‖κ x‖ * ‖κ x‖
    rw [map_mul, map_star, CStarRing.norm_star_mul_self]

section Extension

variable {Φ : N →ₐ[ℂ] Module.End ℂ R} {S : NonUnitalStarSubalgebra ℂ R}
  {W : Type*} [NonUnitalCStarAlgebra W] (e : S →⋆ₙₐ[ℂ] W) {Q : Type*} [NonUnitalCStarAlgebra Q]
  (κ : R →⋆ₙₐ[ℂ] Q)

/-- [The map x ↦ κ(n x) on S](goal). -/
def multiplierMap (Φ : N →ₐ[ℂ] Module.End ℂ R) (S : NonUnitalStarSubalgebra ℂ R) (n : N) :
    S →ₗ[ℂ] Q where
  toFun x := κ (Φ n x)
  map_add' x y := by
    change κ (Φ n ((x : R) + y)) = _
    rw [map_add, map_add]
  map_smul' c x := by
    change κ (Φ n (c • (x : R))) = _
    rw [map_smul, map_smul]
    rfl

/-- [The extension of the map x ↦ κ(n x) to W](goal). -/
def extendedMultiplier (Φ : N →ₐ[ℂ] Module.End ℂ R) (n : N) : W →L[ℂ] Q :=
  (multiplierMap κ Φ S n).extendOfNorm (e : S →ₗ[ℂ] W)

variable (hΦ : IsCommutingMultiplier Φ S) (he : DenseRange e) (h : ∀ x : S, ‖κ x‖ ≤ ‖e x‖)

include hΦ h in
lemma norm_multiplierMap_le (n : N) (x : S) : ‖multiplierMap κ Φ S n x‖ ≤ ‖n‖ * ‖e x‖ :=
  ((isCStarSeminorm_normSeminorm κ).apply_le Φ hΦ.star_mul n x).trans
    (mul_le_mul_of_nonneg_left (h x) (norm_nonneg n))

include hΦ he h in
lemma extendedMultiplier_apply (n : N) (x : S) :
    extendedMultiplier e κ Φ n (e x) = κ (Φ n x) :=
  LinearMap.extendOfNorm_eq (f := multiplierMap κ Φ S n) (e := (e : S →ₗ[ℂ] W)) he
    ⟨‖n‖, norm_multiplierMap_le e κ hΦ h n⟩ x

include hΦ he h in
lemma extendedMultiplier_mul (n m : N) (v w : W) :
    extendedMultiplier e κ Φ n v * extendedMultiplier e κ Φ m w =
      extendedMultiplier e κ Φ (n * m) (v * w) := by
  refine he.induction_on₂ (p := fun v w ↦
    extendedMultiplier e κ Φ n v * extendedMultiplier e κ Φ m w =
      extendedMultiplier e κ Φ (n * m) (v * w))
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun x y ↦ ?_) v w
  rw [← map_mul e, extendedMultiplier_apply e κ hΦ he h, extendedMultiplier_apply e κ hΦ he h,
    extendedMultiplier_apply e κ hΦ he h, ← map_mul κ, ← hΦ.map_mul, hΦ.comm m x x.2,
    map_mul Φ, Module.End.mul_apply]
  rfl

include hΦ he h in
lemma star_extendedMultiplier (n : N) (w : W) :
    star (extendedMultiplier e κ Φ n w) = extendedMultiplier e κ Φ (star n) (star w) := by
  refine he.induction_on (p := fun w ↦
    star (extendedMultiplier e κ Φ n w) = extendedMultiplier e κ Φ (star n) (star w)) w
    (isClosed_eq (by fun_prop) (by fun_prop)) fun x ↦ ?_
  rw [← map_star e, extendedMultiplier_apply e κ hΦ he h, extendedMultiplier_apply e κ hΦ he h,
    ← map_star κ, hΦ.map_star n x x.2]
  rfl

include hΦ he h in
lemma extendedMultiplier_add (n m : N) (w : W) : extendedMultiplier e κ Φ (n + m) w =
    extendedMultiplier e κ Φ n w + extendedMultiplier e κ Φ m w := by
  refine he.induction_on (p := fun w ↦ extendedMultiplier e κ Φ (n + m) w =
    extendedMultiplier e κ Φ n w + extendedMultiplier e κ Φ m w) w
    (isClosed_eq (by fun_prop) (by fun_prop)) fun x ↦ ?_
  rw [extendedMultiplier_apply e κ hΦ he h, extendedMultiplier_apply e κ hΦ he h,
    extendedMultiplier_apply e κ hΦ he h, map_add Φ, LinearMap.add_apply, map_add κ]

include hΦ he h in
lemma extendedMultiplier_smul (c : ℂ) (n : N) (w : W) :
    extendedMultiplier e κ Φ (c • n) w = c • extendedMultiplier e κ Φ n w := by
  refine he.induction_on (p := fun w ↦
    extendedMultiplier e κ Φ (c • n) w = c • extendedMultiplier e κ Φ n w) w
    (isClosed_eq (by fun_prop) (by fun_prop)) fun x ↦ ?_
  rw [extendedMultiplier_apply e κ hΦ he h, extendedMultiplier_apply e κ hΦ he h, map_smul Φ,
    LinearMap.smul_apply, map_smul κ]

/-- [The *-homomorphism n ⊗ x ↦ κ(n x) from N ⊗ W to Q](goal). -/
def multiplierTensor : N ⊗[ℂ] W →⋆ₙₐ[ℂ] Q :=
  let Θ : N ⊗[ℂ] W →ₗ[ℂ] Q := TensorProduct.lift (LinearMap.mk₂ ℂ
    (fun n w ↦ extendedMultiplier e κ Φ n w) (extendedMultiplier_add e κ hΦ he h)
    (extendedMultiplier_smul e κ hΦ he h) (fun n v w ↦ map_add _ v w) fun c n w ↦ map_smul _ c w)
  { Θ with
    map_zero' := map_zero Θ
    map_mul' := fun x y ↦ by
      change Θ (x * y) = Θ x * Θ y
      induction x with
      | zero => simp only [zero_mul, map_zero]
      | add x x' hx hx' => simp only [add_mul, map_add, hx, hx']
      | tmul n v =>
        induction y with
        | zero => simp only [mul_zero, map_zero]
        | add y y' hy hy' => simp only [mul_add, map_add, hy, hy']
        | tmul m w =>
          rw [Algebra.TensorProduct.tmul_mul_tmul]
          exact (extendedMultiplier_mul e κ hΦ he h n m v w).symm
    map_star' := fun x ↦ by
      change Θ (star x) = star (Θ x)
      induction x with
      | zero => simp only [star_zero, map_zero]
      | add x x' hx hx' => simp only [star_add, map_add, hx, hx']
      | tmul n v =>
        rw [TensorProduct.star_tmul]
        exact (star_extendedMultiplier e κ hΦ he h n v).symm }

lemma multiplierTensor_tmul (n : N) (x : S) :
    multiplierTensor e κ hΦ he h (n ⊗ₜ[ℂ] e x) = κ (Φ n x) :=
  extendedMultiplier_apply e κ hΦ he h n x

/-- If [N is simple](hyp:hN) and [W has the norm of κ](hyp:h1), then [the map of N ⊗ W to Q is
injective](goal). -/
theorem multiplierTensor_injective (hN : IsSimpleRing N) (h1 : ∀ x : S, ‖κ x‖ = ‖e x‖) :
    Function.Injective (multiplierTensor e κ hΦ he h) := by
  have := isCentral_of_isSimpleRing N
  let Θ := multiplierTensor e κ hΦ he h
  let r := normSeminorm Θ
  have hr : IsCStarSeminorm r := isCStarSeminorm_normSeminorm Θ
  have hr0 (z) : z ∈ LinearMap.ker (Θ : N ⊗[ℂ] W →ₗ[ℂ] Q) ↔ r z = 0 :=
    LinearMap.mem_ker.trans norm_eq_zero.symm
  have hl (a : N) (z : N ⊗[ℂ] W) (hz : r z = 0) :
      r ((LinearMap.mulLeft ℂ a).rTensor W z) = 0 := by
    have h2 : (LinearMap.mulLeft ℂ a).rTensor W z =
        leftUnitizationAction N W (a : Unitization ℂ N) z := by
      clear hz
      induction z with
      | zero => simp only [map_zero]
      | add z z' h h' => simp only [map_add, h, h']
      | tmul n w =>
        rw [leftUnitizationAction_tmul, LinearMap.rTensor_tmul, unitizationAction_inr]
        rfl
    rw [h2]
    refine le_antisymm ((hr.left_le _ z).trans ?_) (apply_nonneg r _)
    rw [hz, mul_zero]
  have hker : LinearMap.ker (Θ : N ⊗[ℂ] W →ₗ[ℂ] Q) = ⊥ := by
    refine eq_bot_of_invariant (fun a z hz ↦ (hr0 _).mpr (hl a z ((hr0 z).mp hz)))
      (fun a z hz ↦ (hr0 _).mpr ?_) fun w hw ↦ ?_
    · have h2 : (LinearMap.mulRight ℂ a).rTensor W z =
          star ((LinearMap.mulLeft ℂ (star a)).rTensor W (star z)) := by
        clear hz
        induction z with
        | zero => simp only [map_zero, star_zero]
        | add z z' h h' => simp only [map_add, star_add, h, h']
        | tmul n w =>
          rw [TensorProduct.star_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
            TensorProduct.star_tmul, star_star, LinearMap.mulLeft_apply, star_mul, star_star,
            star_star, LinearMap.mulRight_apply]
      rw [h2, hr.map_star]
      exact hl _ _ ((hr.map_star z).trans ((hr0 z).mp hz))
    · have h2 (w : W) : ‖extendedMultiplier e κ Φ (1 : N) w‖ = ‖w‖ := by
        refine he.induction_on (p := fun w ↦ ‖extendedMultiplier e κ Φ (1 : N) w‖ = ‖w‖) w
          (isClosed_eq (by fun_prop) (by fun_prop)) fun x ↦ ?_
        rw [extendedMultiplier_apply e κ hΦ he h, map_one, Module.End.one_apply, h1]
      exact norm_eq_zero.mp ((h2 w).symm.trans ((hr0 _).mp hw))
  exact LinearMap.ker_eq_bot.mp hker

end Extension

section Comparison

variable [StarModule ℂ R] [IsScalarTower ℂ R R] [SMulCommClass ℂ R R]

/-- [The completion of an involutive algebra](goal) for [a C*-seminorm](hyp:hp). -/
def completionData {p : RingSeminorm R} (hp : IsCStarSeminorm p) :
    CanonicalCStarCompletion.Data R where
  seminorm := Seminorm.of p (map_add_le_add p) hp.map_smul
  mul_le := map_mul_le_mul p
  star_eq := hp.map_star
  cstar := hp.map_star_mul_self

variable {Φ : N →ₐ[ℂ] Module.End ℂ R} {S : NonUnitalStarSubalgebra ℂ R} {p q : RingSeminorm R}

/-- **Comparison of C*-seminorms on products**: let [N be a simple unital C*-algebra with the
completely positive approximation property](hyp:hNs,hN) that [acts on R by left multipliers which
commute with S](hyp:hΦ). If [two C*-seminorms](hyp:hp,hq) satisfy [q ≤ p on S](hyp:h), then [q ≤ p
on the span of the products n x with x in S](goal). -/
theorem le_on_products [PartialOrder N] [StarOrderedRing N] (hNs : IsSimpleRing N)
    (hN : CompletelyPositiveApproximationProperty N) (hp : IsCStarSeminorm p)
    (hq : IsCStarSeminorm q) (hΦ : IsCommutingMultiplier Φ S) (h : ∀ x ∈ S, q x ≤ p x) {z : R}
    (hz : z ∈ Submodule.span ℂ {y | ∃ n, ∃ x ∈ S, Φ n x = y}) : q z ≤ p z := by
  let κp := CanonicalCStarCompletion.of (completionData hp)
  let κq := CanonicalCStarCompletion.of (completionData hq)
  have hκp (x : R) : ‖κp x‖ = p x := CanonicalCStarCompletion.norm_of _ x
  have hκq (x : R) : ‖κq x‖ = q x := CanonicalCStarCompletion.norm_of _ x
  let j : S →⋆ₙₐ[ℂ] R := NonUnitalStarSubalgebraClass.subtype S
  have hj := isCStarSeminorm_normSeminorm (κp.comp j)
  let e := CanonicalCStarCompletion.of (completionData hj)
  have he : DenseRange e := CanonicalCStarCompletion.denseRange_of _
  have hep (x : S) : ‖κp x‖ = ‖e x‖ :=
    (CanonicalCStarCompletion.norm_of (completionData hj) x).symm
  have heq (x : S) : ‖κq x‖ ≤ ‖e x‖ := by
    rw [← hep, hκp, hκq]
    exact h x x.2
  let Θp := multiplierTensor e κp hΦ he fun x ↦ (hep x).le
  let Θq := multiplierTensor e κq hΦ he heq
  obtain ⟨t, ht, ht'⟩ : ∃ t, Θp t = κp z ∧ Θq t = κq z := by
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨n, x, hx, rfl⟩ := hz
      exact ⟨n ⊗ₜ e ⟨x, hx⟩, multiplierTensor_tmul e κp hΦ he _ n ⟨x, hx⟩,
        multiplierTensor_tmul e κq hΦ he heq n ⟨x, hx⟩⟩
    | zero => exact ⟨0, by simp only [map_zero], by simp only [map_zero]⟩
    | add x y _ _ hx hy =>
      obtain ⟨s, hs, hs'⟩ := hx
      obtain ⟨t, ht, ht'⟩ := hy
      exact ⟨s + t, by simp only [map_add, hs, ht], by simp only [map_add, hs', ht']⟩
    | smul c x _ hx =>
      obtain ⟨s, hs, hs'⟩ := hx
      exact ⟨c • s, by simp only [map_smul, hs], by simp only [map_smul, hs']⟩
  have h1 : normSeminorm Θq t ≤ normSeminorm Θp t :=
    le_of_completelyPositiveApproximation hN (isCStarSeminorm_normSeminorm Θq)
      (isCStarSeminorm_normSeminorm Θp) (fun x hx ↦
        (map_eq_zero_iff Θp (multiplierTensor_injective e κp hΦ he _ hNs hep)).mp
          (norm_eq_zero.mp hx)) t
  change ‖Θq t‖ ≤ ‖Θp t‖ at h1
  rwa [ht, ht', hκp, hκq] at h1

end Comparison

end Toolkit.Staging.NuclearTensorPowers
