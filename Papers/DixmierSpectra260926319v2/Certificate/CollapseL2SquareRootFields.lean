module

public import Papers.DixmierSpectra260926319v2.Certificate.CollapseL2DominatedDefects
public import Papers.DixmierSpectra260926319v2.PaperSqrt

/-!
# Positive square-root fields as unit vectors in L²

The Hilbert–Schmidt norm square is the trace of the positive operator.
A strongly measurable field of such roots of trace-one operators therefore
gives an L² class of norm one on a probability space.
-/

@[expose] public section

universe u w

namespace Papers.DixmierSpectra260926319v2.Certificate

open MeasureTheory
open scoped ENNReal MeasureTheory
open Toolkit.Foundations.Operator.Schatten

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SecondCountableTopology H]

/-- The root of a positive trace-class operator has squared Hilbert–Schmidt
norm equal to the real part of the trace. -/
theorem collapse_positiveSqrt_sq_norm (s : PositiveSchatten1 H) :
    ‖positiveSchatten1Sqrt s‖ ^ 2 = ((traceData H).trace s.1).re := by
  let r := positiveSchatten1Sqrt s
  have hRoot : (hsData H).toOperator r = CFC.sqrt ((traceData H).toOperator s.1) :=
    (traceData H).positiveSqrt_operator s.1 s.2
  have hProd : (traceData H).product ((hsData H).adjoint r) r = s.1 := by
    apply (traceData H).injective
    rw [(traceData H).product_operator, (hsData H).adjoint_operator, hRoot]
    change star (CFC.sqrt ((traceData H).toOperator s.1)) *
        CFC.sqrt ((traceData H).toOperator s.1) = (traceData H).toOperator s.1
    rw [(IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)).star_eq]
    exact CFC.sqrt_mul_sqrt_self _ s.2
  have hInner : inner ℂ r r = (traceData H).trace s.1 := by
    rw [(traceData H).hilbertSchmidt_inner_trace, hProd]
  exact (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) r).trans
    (congrArg (RCLike.re : ℂ → ℝ) hInner)

theorem collapse_positiveSqrt_sq_norm_one
    (s : PositiveSchatten1 H) (hTrace : (traceData H).trace s.1 = 1) :
    ‖positiveSchatten1Sqrt s‖ ^ 2 = 1 := by
  rw [collapse_positiveSqrt_sq_norm, hTrace, Complex.one_re]

/-- The trace-one condition gives both square integrability and the unit
norm of the class of roots. -/
theorem exists_L2_unit_root_field {X : Type w} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (ρ : X → PositiveSchatten1 H)
    (hMeas : AEStronglyMeasurable (fun x => positiveSchatten1Sqrt (ρ x)) μ)
    (hTrace : ∀ᵐ x ∂μ, (traceData H).trace (ρ x).1 = 1) :
    ∃ f : Lp (Schatten2 H) 2 μ, ‖f‖ = 1 ∧
      ∀ᵐ x ∂μ, f x = positiveSchatten1Sqrt (ρ x) := by
  let root (x : X) := positiveSchatten1Sqrt (ρ x)
  have hUnitSq : ∀ᵐ x ∂μ, ‖root x‖ ^ 2 = 1 :=
    hTrace.mono (fun x hx => collapse_positiveSqrt_sq_norm_one (ρ x) hx)
  have hLp : MemLp root 2 μ := (memLp_two_iff_integrable_sq_norm hMeas).mpr
    ((integrable_congr hUnitSq).mpr (integrable_const 1))
  let f := hLp.toLp root
  have hRep : ∀ᵐ x ∂μ, f x = root x := hLp.coeFn_toLp
  have hEq : (fun x => ‖f x‖ ^ 2) =ᵐ[μ] (fun _ => (1 : ℝ)) := by
    filter_upwards [hRep, hUnitSq] with x hx hOne
    rw [hx, hOne]
  have hSq : ‖f‖ ^ 2 = 1 := by
    rw [collapse_L2_norm_sq_eq_integral, integral_congr_ae hEq]
    simp
  have hNorm : ‖f‖ = 1 := by
    calc
      ‖f‖ = Real.sqrt (‖f‖ ^ 2) := (Real.sqrt_sq (norm_nonneg f)).symm
      _ = 1 := by rw [hSq, Real.sqrt_one]
  exact ⟨f, hNorm, hRep⟩

end Papers.DixmierSpectra260926319v2.Certificate
