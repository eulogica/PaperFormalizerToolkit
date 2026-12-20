module

public import Papers.DixmierSpectra260926319v2.Certificate.ReducedPointCrossedContinuity
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Averaging the regular point representations

Integrate the continuous Hilbert-space-valued orbit of each vector. This
constructs the bounded operator determined by the averaged matrix coefficients.
Invariance of the averaging measure gives the formula on regular monomials.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open MeasureTheory
open scoped BigOperators CStarAlgebra ENNReal

variable (Γ X : Type*) [Group Γ] [MulAction Γ X] [TopologicalSpace X] [CompactSpace X]
  [ContinuousConstSMul Γ X] [MeasurableSpace X] [BorelSpace X]

local notation "H" => CrossedPointL2 Γ
local notation "A" => ReducedPointCrossedProduct Γ X
local notation "Op" => H →L[ℂ] H

variable (μ : Measure X) [IsProbabilityMeasure μ]

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 140000

theorem integrable_reducedPointCrossedRepresentation_apply (b : A) (v : H) :
    Integrable (fun x : X => reducedPointCrossedRepresentation Γ X x b v) μ :=
  (continuous_reducedPointCrossedRepresentation_apply b v).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The vector integral is bounded by the product of the two norms. -/
theorem norm_reducedPointHaarAverage_vector_le (b : A) (v : H) :
    ‖∫ x, reducedPointCrossedRepresentation Γ X x b v ∂μ‖ ≤ ‖b‖ * ‖v‖ := by
  have h (x : X) : ‖reducedPointCrossedRepresentation Γ X x b v‖ ≤ ‖b‖ * ‖v‖ := by
    have hEval : ‖reducedPointCrossedRepresentation Γ X x b‖ ≤ ‖b‖ :=
      lp.norm_apply_le_norm (p := ∞) (by simp) b.val x
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right hEval (norm_nonneg v))
  simpa only [probReal_univ, mul_one] using
    (norm_integral_le_of_norm_le_const (μ := μ) (Filter.Eventually.of_forall h))

/-- The bounded operator given by the probability average of each vector orbit. -/
noncomputable def reducedPointHaarAverage : A →ₗ[ℂ] Op where
  toFun b :=
    ({ toFun := fun v => ∫ x, reducedPointCrossedRepresentation Γ X x b v ∂μ
       map_add' v w := by
         simp only [map_add]
         exact integral_add
           (integrable_reducedPointCrossedRepresentation_apply Γ X μ b v)
           (integrable_reducedPointCrossedRepresentation_apply Γ X μ b w)
       map_smul' c v := by
         simp only [map_smul, RingHom.id_apply]
         exact integral_smul c (fun x => reducedPointCrossedRepresentation Γ X x b v) } :
      H →ₗ[ℂ] H).mkContinuous ‖b‖ (norm_reducedPointHaarAverage_vector_le Γ X μ b)
  map_add' b d := by
    apply ContinuousLinearMap.ext
    intro v
    change (∫ x, reducedPointCrossedRepresentation Γ X x (b + d) v ∂μ) =
      (∫ x, reducedPointCrossedRepresentation Γ X x b v ∂μ) +
        (∫ x, reducedPointCrossedRepresentation Γ X x d v ∂μ)
    simp only [map_add, ContinuousLinearMap.add_apply]
    exact integral_add
      (integrable_reducedPointCrossedRepresentation_apply Γ X μ b v)
      (integrable_reducedPointCrossedRepresentation_apply Γ X μ d v)
  map_smul' c b := by
    apply ContinuousLinearMap.ext
    intro v
    change (∫ x, reducedPointCrossedRepresentation Γ X x (c • b) v ∂μ) =
      c • (∫ x, reducedPointCrossedRepresentation Γ X x b v ∂μ)
    simp only [map_smul, ContinuousLinearMap.smul_apply]
    exact integral_smul c (fun x => reducedPointCrossedRepresentation Γ X x b v)

@[simp]
theorem reducedPointHaarAverage_apply (b : A) (v : H) :
    reducedPointHaarAverage Γ X μ b v =
      ∫ x, reducedPointCrossedRepresentation Γ X x b v ∂μ :=
  rfl

theorem norm_reducedPointHaarAverage_le (b : A) :
    ‖reducedPointHaarAverage Γ X μ b‖ ≤ ‖b‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg b)
    (norm_reducedPointHaarAverage_vector_le Γ X μ b)

/-- The average is contractive as a continuous linear map. -/
noncomputable def reducedPointHaarAverageCLM : A →L[ℂ] Op :=
  (reducedPointHaarAverage Γ X μ).mkContinuous 1 fun b => by
    rw [one_mul]
    exact norm_reducedPointHaarAverage_le Γ X μ b

@[simp]
theorem reducedPointHaarAverageCLM_apply (b : A) :
    reducedPointHaarAverageCLM Γ X μ b = reducedPointHaarAverage Γ X μ b :=
  rfl

/-- The average fixes a constant family of regular operators. -/
theorem reducedPointHaarAverage_of_constant (b : A) (T : Op)
    (h : ∀ x : X, reducedPointCrossedRepresentation Γ X x b = T) :
    reducedPointHaarAverage Γ X μ b = T := by
  apply ContinuousLinearMap.ext
  intro v
  rw [reducedPointHaarAverage_apply]
  exact integral_eq_const (Filter.Eventually.of_forall fun x =>
    congrArg (fun R : Op => R v) (h x))

/-- On a regular monomial, average the coefficient and retain the group shift. -/
theorem reducedPointHaarAverage_monomial
    (hInv : ∀ t : Γ, MeasurePreserving (fun x : X => t • x) μ μ)
    (f : C(X, ℂ)) (g : Γ) :
    reducedPointHaarAverage Γ X μ
      (reducedPointCrossedCoefficient Γ X f * reducedPointCrossedGenerator Γ X g) =
        (∫ x, f x ∂μ) • (regularPointLeftShift Γ g : Op) := by
  apply ContinuousLinearMap.ext
  intro v
  apply lp.ext
  funext t
  rw [reducedPointHaarAverage_apply]
  let e : H →L[ℂ] ℂ := lp.evalCLM ℂ (fun _ : Γ => ℂ) 2 t
  change e (∫ x, reducedPointCrossedRepresentation Γ X x
    (reducedPointCrossedCoefficient Γ X f * reducedPointCrossedGenerator Γ X g) v ∂μ) =
      (∫ x, f x ∂μ) * v (g⁻¹ * t)
  rw [← e.integral_comp_comm (integrable_reducedPointCrossedRepresentation_apply Γ X μ _ v)]
  calc
    (∫ x, e (reducedPointCrossedRepresentation Γ X x
        (reducedPointCrossedCoefficient Γ X f * reducedPointCrossedGenerator Γ X g) v) ∂μ) =
        ∫ x, f (t • x) * v (g⁻¹ * t) ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with x
      change reducedPointCrossedRepresentation Γ X x
        (reducedPointCrossedCoefficient Γ X f * reducedPointCrossedGenerator Γ X g) v t = _
      rw [map_mul]
      change reducedPointCrossedRepresentation Γ X x (reducedPointCrossedCoefficient Γ X f)
        (reducedPointCrossedRepresentation Γ X x (reducedPointCrossedGenerator Γ X g) v) t = _
      rw [reducedPointCrossedRepresentation_coefficient, reducedPointCrossedRepresentation_generator]
    _ = (∫ x, f (t • x) ∂μ) * v (g⁻¹ * t) := integral_mul_const _ _
    _ = (∫ x, f x ∂μ) * v (g⁻¹ * t) := by
      have hMeasure : (∫ x, f (t • x) ∂μ) = ∫ x, f x ∂μ :=
        (hInv t).integral_comp (Homeomorph.smul (α := X) t).measurableEmbedding
          (f : X → ℂ)
      exact congrArg (fun z : ℂ => z * v (g⁻¹ * t)) hMeasure

/-- The monomial formula extends by linearity to finite regular sums. -/
theorem reducedPointHaarAverage_finiteSum
    (hInv : ∀ t : Γ, MeasurePreserving (fun x : X => t • x) μ μ)
    (s : Finset Γ) (f : Γ → C(X, ℂ)) :
    reducedPointHaarAverage Γ X μ
      (∑ g ∈ s, reducedPointCrossedCoefficient Γ X (f g) * reducedPointCrossedGenerator Γ X g) =
        ∑ g ∈ s, (∫ x, f g x ∂μ) • (regularPointLeftShift Γ g : Op) := by
  simp only [map_sum, reducedPointHaarAverage_monomial Γ X μ hInv]

end Papers.DixmierSpectra260926319v2.Certificate
