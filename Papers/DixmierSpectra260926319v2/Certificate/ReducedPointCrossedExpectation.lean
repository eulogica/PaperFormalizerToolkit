module

public import Papers.DixmierSpectra260926319v2.Certificate.ReducedPointCrossedContinuity
public import Papers.DixmierSpectra260926319v2.Certificate.ReducedPointCrossedOrbit
public import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# The coefficient expectation on the reduced regular algebra

The identity-vector coefficient is a contractive map to the continuous
coefficient algebra. The right-shift intertwiner transfers vanishing of
the identity-vector squared norm to every basis vector.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open scoped ENNReal InnerProductSpace

variable {Γ X : Type*} [Group Γ] [DecidableEq Γ] [MulAction Γ X]
  [TopologicalSpace X] [CompactSpace X] [ContinuousConstSMul Γ X]

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 140000

/-- Identity-vector matrix coefficient of a regular point representation. -/
noncomputable def reducedPointCrossedExpectationLinear :
    ReducedPointCrossedProduct Γ X →ₗ[ℂ] C(X, ℂ) where
  toFun b :=
    ⟨fun x => reducedPointCrossedRepresentation Γ X x b
        (lp.single 2 (1 : Γ) (1 : ℂ)) (1 : Γ),
      (lp.evalCLM ℂ (fun _ : Γ => ℂ) 2 (1 : Γ)).continuous.comp
        (continuous_reducedPointCrossedRepresentation_apply b (lp.single 2 (1 : Γ) (1 : ℂ)))⟩
  map_add' b c := by
    ext x
    rfl
  map_smul' z b := by
    ext x
    rfl

theorem norm_reducedPointCrossedExpectationLinear_le (b : ReducedPointCrossedProduct Γ X) :
    ‖reducedPointCrossedExpectationLinear b‖ ≤ ‖b‖ := by
  apply (ContinuousMap.norm_le (reducedPointCrossedExpectationLinear b) (norm_nonneg b)).mpr
  intro x
  let δ : CrossedPointL2 Γ := lp.single 2 (1 : Γ) (1 : ℂ)
  let B : ReducedPointCrossedAmbient Γ X := b.val
  change ‖B x δ (1 : Γ)‖ ≤ ‖B‖
  calc
    ‖B x δ (1 : Γ)‖ ≤ ‖B x δ‖ := lp.norm_apply_le_norm (p := 2) (by simp) _ _
    _ ≤ ‖B x‖ * ‖δ‖ := (B x).le_opNorm δ
    _ = ‖B x‖ := by simp [δ, lp.norm_single]
    _ ≤ ‖B‖ := lp.norm_apply_le_norm (p := ∞) (by simp) B x

/-- The bounded coefficient map into the continuous functions. -/
noncomputable def reducedPointCrossedExpectation :
    ReducedPointCrossedProduct Γ X →L[ℂ] C(X, ℂ) :=
  (reducedPointCrossedExpectationLinear (Γ := Γ) (X := X)).mkContinuous 1 fun b => by
    simpa only [one_mul] using norm_reducedPointCrossedExpectationLinear_le b

theorem norm_reducedPointCrossedExpectation_le :
    ‖(reducedPointCrossedExpectation :
      ReducedPointCrossedProduct Γ X →L[ℂ] C(X, ℂ))‖ ≤ 1 :=
  (reducedPointCrossedExpectationLinear (Γ := Γ) (X := X)).mkContinuous_norm_le
    zero_le_one fun b => by
      simpa only [one_mul] using norm_reducedPointCrossedExpectationLinear_le b

theorem reducedPointCrossedExpectation_apply (b : ReducedPointCrossedProduct Γ X) (x : X) :
    reducedPointCrossedExpectation b x =
      reducedPointCrossedRepresentation Γ X x b (lp.single 2 (1 : Γ) (1 : ℂ)) (1 : Γ) :=
  rfl

theorem reducedPointCrossedExpectation_coefficient (f : C(X, ℂ)) :
    reducedPointCrossedExpectation (reducedPointCrossedCoefficient Γ X f) = f := by
  apply ContinuousMap.ext
  intro x
  rw [reducedPointCrossedExpectation_apply, reducedPointCrossedRepresentation_coefficient,
    one_smul, lp.single_apply_self, mul_one]

/-- The pointwise positivity and squared norm formula. -/
theorem reducedPointCrossedExpectation_star_mul_self (b : ReducedPointCrossedProduct Γ X)
    (x : X) :
    reducedPointCrossedExpectation (star b * b) x =
      (‖reducedPointCrossedRepresentation Γ X x b (lp.single 2 (1 : Γ) (1 : ℂ))‖ : ℂ) ^ 2 := by
  let δ : CrossedPointL2 Γ := lp.single 2 (1 : Γ) (1 : ℂ)
  let A := reducedPointCrossedRepresentation Γ X x b
  calc
    reducedPointCrossedExpectation (star b * b) x =
        ⟪δ, reducedPointCrossedRepresentation Γ X x (star b * b) δ⟫_ℂ := by
      rw [reducedPointCrossedExpectation_apply]
      simp [δ, lp.inner_single_left, RCLike.inner_apply]
    _ = ⟪A δ, A δ⟫_ℂ := by
      rw [map_mul, map_star, ContinuousLinearMap.star_eq_adjoint]
      exact A.adjoint_inner_right δ (A δ)
    _ = (‖A δ‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K _

/-- Right translation sends the basis vector at `t` to that at `t g⁻¹`. -/
theorem regularPointRightShift_apply_single (g t : Γ) (z : ℂ) :
    regularPointRightShift g (lp.single 2 t z : CrossedPointL2 Γ) =
      lp.single 2 (t * g⁻¹) z := by
  apply lp.ext
  funext r
  change regularPointRightShift g (lp.single 2 t z) r =
    (lp.single 2 (t * g⁻¹) z : CrossedPointL2 Γ) r
  rw [regularPointRightShift_apply]
  by_cases hr : r = t * g⁻¹
  · subst r
    simp only [inv_mul_cancel_right, lp.single_apply_self]
  · have ht : r * g ≠ t := by
      intro h
      apply hr
      calc
        r = (r * g) * g⁻¹ := (mul_inv_cancel_right r g).symm
        _ = t * g⁻¹ := congrArg (· * g⁻¹) h
    rw [lp.single_apply_ne (E := fun _ : Γ => ℂ) 2 t z ht, lp.single_apply_ne (E := fun _ : Γ => ℂ) 2 (t * g⁻¹) z hr]

/-- The coefficient map is faithful on positive squares. -/
theorem reducedPointCrossed_eq_zero_of_expectation_star_mul_self
    (b : ReducedPointCrossedProduct Γ X)
    (hb : reducedPointCrossedExpectation (star b * b) = 0) : b = 0 := by
  have hδ (x : X) :
      reducedPointCrossedRepresentation Γ X x b (lp.single 2 (1 : Γ) (1 : ℂ)) = 0 := by
    have hx := congrArg (fun f : C(X, ℂ) => f x) hb
    rw [reducedPointCrossedExpectation_star_mul_self] at hx
    have hsq : (‖reducedPointCrossedRepresentation Γ X x b
        (lp.single 2 (1 : Γ) (1 : ℂ))‖ : ℂ) ^ 2 = 0 := hx
    exact norm_eq_zero.mp (Complex.ofReal_eq_zero.mp (eq_zero_of_pow_eq_zero hsq))
  have hBasis (x : X) (t : Γ) :
      reducedPointCrossedRepresentation Γ X x b (lp.single 2 t (1 : ℂ)) = 0 := by
    have hIntertwine :=
      reducedPointCrossedRightShift_intertwines x t b (lp.single 2 t (1 : ℂ))
    rw [regularPointRightShift_apply_single, mul_inv_cancel, hδ] at hIntertwine
    exact (regularPointRightShift t).map_eq_zero_iff.mp hIntertwine
  apply Subtype.ext
  apply lp.ext
  funext x
  apply ContinuousLinearMap.ext
  intro v
  let A := reducedPointCrossedRepresentation Γ X x b
  have hSingle (t : Γ) : A (lp.single 2 t (v t)) = 0 := by
    have hs : (lp.single 2 t (v t) : CrossedPointL2 Γ) =
        v t • (lp.single 2 t (1 : ℂ) : CrossedPointL2 Γ) := by
      rw [← lp.single_smul, smul_eq_mul, mul_one]
    rw [hs, map_smul, show A (lp.single 2 t (1 : ℂ)) = 0 from hBasis x t, smul_zero]
  change A v = 0
  have hs := (lp.hasSum_single (p := 2) (by simp) v).mapL A
  exact (show HasSum (fun _ : Γ => (0 : CrossedPointL2 Γ)) (A v) from
    by simpa only [hSingle] using hs).unique hasSum_zero

end Papers.DixmierSpectra260926319v2.Certificate
