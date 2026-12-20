module

public import Papers.DixmierSpectra260926319v2.Certificate.CollapseL2PropertyT
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Dominated convergence for the collapse representation

A pointwise upper bound for the squared Hilbert–Schmidt defect transfers
to the L² representative by measure preservation. Convergence of that
bound under a constant majorant gives convergence of the L² defects.
-/

@[expose] public section

universe u v w

namespace Papers.DixmierSpectra260926319v2.Certificate

open Filter MeasureTheory
open scoped ENNReal MeasureTheory Topology
open Toolkit.Foundations.Operator.Schatten
open CollapseS2L2CocyclePointwise CollapseS2L2Representation CollapseS2L2LinearAction
open CollapseS2PhaseQuotientGroup

/-- Express the squared norm of a complex Hilbert-valued L² class as a
real integral. -/
theorem collapse_L2_norm_sq_eq_integral {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {μ : Measure X}
    (f : Lp E 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  calc
    ‖f‖ ^ 2 = RCLike.re (inner ℂ f f) := InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) f
    _ = RCLike.re (∫ x, inner ℂ (f x) (f x) ∂μ) :=
      congrArg (RCLike.re : ℂ → ℝ) (L2.inner_def f f)
    _ = ∫ x, RCLike.re (inner ℂ (f x) (f x)) ∂μ :=
      (integral_re (L2.integrable_inner (𝕜 := ℂ) f f)).symm
    _ = ∫ x, ‖f x‖ ^ 2 ∂μ := by
      refine integral_congr_ae (ae_of_all μ ?_)
      intro x
      exact (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (f x)).symm

/-- Convergence of a bounded majorant for pointwise squared defects
implies convergence of their L² norms. -/
theorem tendsto_L2_norm_zero_of_sq_norm_bound {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {μ : Measure X} [IsFiniteMeasure μ]
    (D : ℕ → Lp E 2 μ) (loss : ℕ → X → ℝ) (bound : ℝ)
    (hLe : ∀ n, ∀ᵐ x ∂μ, ‖D n x‖ ^ 2 ≤ loss n x)
    (hBound : ∀ n, ∀ᵐ x ∂μ, loss n x ≤ bound)
    (hLoss : ∀ᵐ x ∂μ, Tendsto (fun n => loss n x) atTop (𝓝 0)) :
    Tendsto (fun n => ‖D n‖) atTop (𝓝 0) := by
  have hSqLim : ∀ᵐ x ∂μ, Tendsto (fun n => ‖D n x‖ ^ 2) atTop (𝓝 0) := by
    filter_upwards [ae_all_iff.mpr hLe, hLoss] with x hLeX hLossX
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLossX
      (fun n => sq_nonneg _) hLeX
  have hIntegral : Tendsto (fun n => ∫ x, ‖D n x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    have hSquaredMeas (n : ℕ) : AEStronglyMeasurable (fun x => ‖D n x‖ ^ 2) μ :=
      (continuous_pow 2 : Continuous (fun t : ℝ => t ^ 2)).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable (D n)).norm
    have hConvergence := tendsto_integral_of_dominated_convergence
      (F := fun n x => ‖D n x‖ ^ 2) (f := fun _ => (0 : ℝ)) (fun _ : X => bound)
      hSquaredMeas (integrable_const bound)
      (fun n => by
        filter_upwards [hLe n, hBound n] with x h₁ h₂
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact h₁.trans h₂)
      hSqLim
    simpa only [integral_zero] using hConvergence
  have hSq : Tendsto (fun n => ‖D n‖ ^ 2) atTop (𝓝 0) := by
    simpa only [collapse_L2_norm_sq_eq_integral] using hIntegral
  simpa only [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _), Real.sqrt_zero] using hSq.sqrt

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SecondCountableTopology H]
variable {Γ : Type v} [Group Γ]
variable {X : Type w} [MeasurableSpace X] [MulAction Γ X]
variable {μ : Measure X} [IsProbabilityMeasure μ]

/-- The forward covariance bound controls the defect of the inverse-shift
representation in L². -/
theorem tendsto_L2_defect_of_covariance_bound
    (c : BorelProjectiveCocycle (H := H) (Γ := Γ) (X := X) μ) (g : Γ)
    (F : ℕ → Lp (Schatten2 H) 2 μ) (loss : ℕ → X → ℝ) (bound : ℝ)
    (hSq : ∀ n, ∀ᵐ x ∂μ,
      ‖F n (g • x) - projectiveConjugationIsometryEquiv (hsData H) (c.value g x) (F n x)‖ ^ 2
        ≤ loss n x)
    (hBound : ∀ n, ∀ᵐ x ∂μ, loss n x ≤ bound)
    (hLoss : ∀ᵐ x ∂μ, Tendsto (fun n => loss n x) atTop (𝓝 0)) :
    Tendsto (fun n => ‖inducedSchatten2L2Unitary c g (F n) - F n‖) atTop (𝓝 0) := by
  let D (n : ℕ) := inducedSchatten2L2Unitary c g (F n) - F n
  have hQMP := (c.measurePreserving g⁻¹).quasiMeasurePreserving
  refine tendsto_L2_norm_zero_of_sq_norm_bound D (fun n x => loss n (g⁻¹ • x)) bound ?_
    (fun n => hQMP.ae (hBound n)) (hQMP.ae hLoss)
  intro n
  have hEval : ∀ᵐ x ∂μ, inducedSchatten2L2Unitary c g (F n) x =
      projectiveConjugationIsometryEquiv (hsData H) (c.value g (g⁻¹ • x)) (F n (g⁻¹ • x)) :=
    coeFn_inducedSchatten2AEEqFun c g (F n : X →ₘ[μ] Schatten2 H)
  filter_upwards [Lp.coeFn_sub (inducedSchatten2L2Unitary c g (F n)) (F n), hEval,
    hQMP.ae (hSq n)] with x hSub hEvalX hSqX
  change D n x = inducedSchatten2L2Unitary c g (F n) x - F n x at hSub
  rw [hSub, hEvalX, norm_sub_rev]
  simpa only [smul_inv_smul] using hSqX

end Papers.DixmierSpectra260926319v2.Certificate
