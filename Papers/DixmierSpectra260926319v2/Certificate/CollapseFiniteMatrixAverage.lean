module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseTraceRankOne

/-!
# Finite operator averages on trace class

The normalized family of matrix units acts by a finite sum of operator
sandwiches. On a unit-vector density the formula is a sum of genuine
rank-one operators, including the zero terms. The trace condition and
measurability are checked in that concrete formula.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open MeasureTheory InnerProductSpace TopologicalSpace
open scoped BigOperators ComplexOrder
open Toolkit.Foundations.Operator.Schatten

universe u v w

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SecondCountableTopology H]

/-- Multiplication on both sides by bounded operators, on the trace-class space. -/
noncomputable def traceSandwich (A B : BoundedOperator H) (T : Schatten1 H) : Schatten1 H :=
  (traceData H).leftMultiply A ((traceData H).rightMultiply T B)

theorem traceSandwich_operator (A B : BoundedOperator H) (T : Schatten1 H) :
    (traceData H).toOperator (traceSandwich A B T) =
      A.comp (((traceData H).toOperator T).comp B) := by
  rw [traceSandwich, (traceData H).leftMultiply_operator, (traceData H).rightMultiply_operator]

/-- The continuous linear form of the two ideal multiplications. -/
noncomputable def traceSandwichCLM (A B : BoundedOperator H) :
    Schatten1 H →L[ℂ] Schatten1 H := by
  let L : Schatten1 H →ₗ[ℂ] Schatten1 H :=
    { toFun := traceSandwich A B
      map_add' := fun T S => by
        apply (traceData H).injective
        simp only [map_add, traceSandwich_operator]
        apply ContinuousLinearMap.ext
        intro z
        simp [ContinuousLinearMap.comp_apply]
      map_smul' := fun c T => by
        apply (traceData H).injective
        simp only [map_smul, traceSandwich_operator]
        apply ContinuousLinearMap.ext
        intro z
        simp [ContinuousLinearMap.comp_apply] }
  refine L.mkContinuous (‖A‖ * ‖B‖) (fun T => ?_)
  change ‖traceSandwich A B T‖ ≤ (‖A‖ * ‖B‖) * ‖T‖
  calc
    ‖traceSandwich A B T‖ ≤ ‖A‖ * ‖(traceData H).rightMultiply T B‖ :=
      (traceData H).leftMultiply_bound _ _
    _ ≤ ‖A‖ * (‖T‖ * ‖B‖) :=
      mul_le_mul_of_nonneg_left ((traceData H).rightMultiply_bound T B) (norm_nonneg A)
    _ = _ := by rw [mul_comm ‖T‖ ‖B‖, mul_assoc]

theorem traceSandwichCLM_apply (A B : BoundedOperator H) (T : Schatten1 H) :
    traceSandwichCLM A B T = traceSandwich A B T := rfl

variable {ι : Type v} [Fintype ι]

/-- The finite average in the CAR case of the paper's matrix-unit formula. -/
noncomputable def traceFiniteMatrixAverage (d : ℕ) (A : ι → BoundedOperator H) :
    Schatten1 H →L[ℂ] Schatten1 H :=
  ((d : ℂ)⁻¹) • ∑ i, traceSandwichCLM (A i) (star (A i))

theorem traceSandwich_rankOneDensity (A : BoundedOperator H) {e : H} (he : ‖e‖ = 1) :
    traceSandwich A (star A) (collapseRankOneDensity e) = traceRankOne e (A e) (A e) := by
  apply (traceData H).injective
  rw [traceSandwich_operator, collapseRankOneDensity_operator he, traceRankOne_operator he]
  apply ContinuousLinearMap.ext
  intro z
  simp only [ContinuousLinearMap.comp_apply, rankOne_apply, map_smul,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

theorem traceFiniteMatrixAverage_rankOne (d : ℕ) (A : ι → BoundedOperator H)
    {e : H} (he : ‖e‖ = 1) :
    traceFiniteMatrixAverage d A (collapseRankOneDensity e) =
      ((d : ℂ)⁻¹) • ∑ i, traceRankOne e (A i e) (A i e) := by
  simp only [traceFiniteMatrixAverage, ContinuousLinearMap.smul_apply, sum_apply,
    traceSandwichCLM_apply, traceSandwich_rankOneDensity _ he]

theorem traceFiniteMatrixAverage_rankOne_nonneg (d : ℕ) (A : ι → BoundedOperator H)
    {e : H} (he : ‖e‖ = 1) :
    0 ≤ (traceData H).toOperator (traceFiniteMatrixAverage d A (collapseRankOneDensity e)) := by
  rw [traceFiniteMatrixAverage_rankOne d A he, map_smul, map_sum]
  simp only [traceRankOne_operator he]
  apply (ContinuousLinearMap.nonneg_iff_isPositive _).mpr
  have hc : 0 ≤ ((d : ℂ)⁻¹) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.zero_le_real]
    exact inv_nonneg.mpr (Nat.cast_nonneg d)
  exact (ContinuousLinearMap.isPositive_sum Finset.univ
    (fun i _ => isPositive_rankOne_self (A i e))).smul_of_nonneg hc

/-- The matrix-unit normalization gives trace one for the averaged density. -/
theorem traceFiniteMatrixAverage_rankOne_trace {d : ℕ} (hd : d ≠ 0)
    (A : ι → BoundedOperator H)
    (hA : (∑ i, star (A i) * A i) = (d : ℂ) • (1 : BoundedOperator H))
    {e : H} (he : ‖e‖ = 1) :
    (traceData H).trace (traceFiniteMatrixAverage d A (collapseRankOneDensity e)) =
      (traceData H).trace (collapseRankOneDensity e) := by
  rw [traceFiniteMatrixAverage_rankOne d A he, map_smul, map_sum, collapseRankOneDensity_trace he]
  simp only [trace_traceRankOne he]
  have hSum : (∑ i, inner ℂ (A i e) (A i e)) = (d : ℂ) := by
    calc
      (∑ i, inner ℂ (A i e) (A i e)) = ∑ i, inner ℂ e ((star (A i) * A i) e) := by
        apply Finset.sum_congr rfl
        intro i _
        change inner ℂ (A i e) (A i e) = inner ℂ e ((star (A i)) (A i e))
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
      _ = inner ℂ e ((∑ i, star (A i) * A i) e) := by
        rw [sum_apply, inner_sum]
      _ = (d : ℂ) := by
        rw [hA, ContinuousLinearMap.smul_apply]
        simp [inner_smul_right, inner_self_eq_norm_sq_to_K, he]
  rw [hSum, smul_eq_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hd)]

variable {X : Type w} [MeasurableSpace X]

set_option maxHeartbeats 1200000 in
/-- Measurability reduces to finitely many vector evaluations, with no parameterized integration. -/
theorem measurable_traceFiniteMatrixAverage_rankOne (d : ℕ) (A : X → ι → BoundedOperator H)
    {e : H} (he : ‖e‖ = 1)
    (hA : ∀ i, @Measurable X H ‹MeasurableSpace X› (borel H) (fun x => A x i e)) :
    @Measurable X (Schatten1 H) ‹MeasurableSpace X› (borel (Schatten1 H))
      (fun x => traceFiniteMatrixAverage d (A x) (collapseRankOneDensity e)) := by
  letI : MeasurableSpace H := borel H
  letI : BorelSpace H := ⟨rfl⟩
  letI : MeasurableSpace (Schatten1 H) := borel _
  letI : BorelSpace (Schatten1 H) := ⟨rfl⟩
  let P : (ι → H) → Schatten1 H := fun v => ((d : ℂ)⁻¹) • ∑ i, traceRankOne e (v i) (v i)
  have hSum : Continuous (fun v : ι → H => ∑ i, traceRankOne e (v i) (v i)) := by
    apply continuous_finsetSum
    intro i _
    have hPair : Continuous (fun v : ι → H => (v i, v i)) :=
      (continuous_apply i).prodMk (continuous_apply i)
    have hComposition := (continuous_traceRankOne he).comp hPair
    change Continuous (fun v : ι → H => traceRankOne e (v i) (v i)) at hComposition
    exact hComposition
  have hP : Continuous P := hSum.const_smul ((d : ℂ)⁻¹)
  have hEv : Measurable (fun x : X => fun i : ι => A x i e) :=
    measurable_pi_iff.mpr hA
  have hMeas : Measurable (fun x : X => P (fun i => A x i e)) := hP.measurable.comp hEv
  have hFormula :
      (fun x => traceFiniteMatrixAverage d (A x) (collapseRankOneDensity e)) =
        (fun x => P (fun i => A x i e)) := by
    funext x
    exact traceFiniteMatrixAverage_rankOne d (A x) he
  rw [hFormula]
  exact hMeas

end Papers.DixmierSpectra260926319v2.Certificate
