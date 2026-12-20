module

public import Papers.DixmierSpectra260926319v2.Certificate.CollapseL2SquareRootFields
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseInvariantDensity
import Mathlib.Tactic.Choose
import Mathlib.Tactic.NormNum

/-!
# Trace-norm covariance errors yield an invariant L² vector

The positive square root commutes with unitary conjugation. For trace-one
fields, the covariance error is at most two. Powers–Størmer and dominated
convergence transfer the trace-norm limit to the induced unitary action.
-/

@[expose] public section

universe u v w

namespace Papers.DixmierSpectra260926319v2.Certificate

open Filter MeasureTheory
open scoped ENNReal MeasureTheory Topology
open Toolkit.Foundations.Operator.Schatten
open CollapseS2Conjugation CollapseS2PhaseQuotient CollapseS2PhaseQuotientGroup
open CollapseS2L2CocyclePointwise CollapseS2L2LinearAction

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SecondCountableTopology H]

private theorem collapse_conjugate_density_operator (s : Schatten1 H) (U : H ≃ₗᵢ[ℂ] H) :
    (traceData H).toOperator (collapseConjugateDensity s U) =
      U.conjStarAlgEquiv ((traceData H).toOperator s) := by
  rw [collapseConjugateDensity, (traceData H).leftMultiply_operator,
    (traceData H).rightMultiply_operator]
  ext x
  rfl

noncomputable def collapseConjugatePositiveDensity (s : PositiveSchatten1 H)
    (U : H ≃ₗᵢ[ℂ] H) : PositiveSchatten1 H :=
  ⟨collapseConjugateDensity s.1 U,
    by
      rw [collapse_conjugate_density_operator]
      exact map_nonneg U.conjStarAlgEquiv s.2⟩

theorem collapse_positiveSchatten1_norm (s : PositiveSchatten1 H) :
    ‖s.1‖ = ((traceData H).trace s.1).re := by
  have hAbs : (traceData H).absoluteValue s.1 = s.1 := by
    apply (traceData H).injective
    rw [(traceData H).absoluteValue_operator, (IsSelfAdjoint.of_nonneg s.2).star_eq]
    exact CFC.sqrt_mul_self _ s.2
  rw [(traceData H).trace_norm_eq_trace_absoluteValue, hAbs]

theorem collapse_positiveSqrt_conjugation (s : PositiveSchatten1 H) (U : H ≃ₗᵢ[ℂ] H) :
    positiveSchatten1Sqrt (collapseConjugatePositiveDensity s U) =
      conjugationLinear (hsData H) U (positiveSchatten1Sqrt s) := by
  apply (hsData H).injective
  let A := (traceData H).toOperator s.1
  have hOp : (hsData H).toOperator
      (conjugationLinear (hsData H) U (positiveSchatten1Sqrt s)) =
      U.conjStarAlgEquiv (CFC.sqrt A) := by
    rw [conjugationLinear_apply, (hsData H).leftMultiply_operator,
      (hsData H).rightMultiply_operator, positiveSchatten1Sqrt,
      (traceData H).positiveSqrt_operator]
    ext x
    rfl
  rw [hOp, positiveSchatten1Sqrt, (traceData H).positiveSqrt_operator]
  change CFC.sqrt ((traceData H).toOperator (collapseConjugateDensity s.1 U)) = _
  rw [collapse_conjugate_density_operator]
  apply CFC.sqrt_unique
  · rw [← map_mul, CFC.sqrt_mul_sqrt_self A s.2]
  · exact map_nonneg U.conjStarAlgEquiv (CFC.sqrt_nonneg A)

variable {Γ : Type v} [Group Γ]
variable {X : Type w} [MeasurableSpace X] [MulAction Γ X]
variable {μ : Measure X} [IsProbabilityMeasure μ]

/-- Trace-norm coalescence of the supplied positive trace-one fields now
feeds a nonzero invariant vector for the fixed L² representation. -/
theorem exists_L2_invariant_of_trace_norm_covariance
    (c : BorelProjectiveCocycle (H := H) (Γ := Γ) (X := X) μ)
    (hT : DiscretePropertyT.{v, max u w} Γ)
    (U : Γ → X → (H ≃ₗᵢ[ℂ] H))
    (hLift : ∀ g x, c.value g x = Quotient.mk (scalarPhaseSetoid (H := H)) (U g x))
    (ρ : ℕ → X → PositiveSchatten1 H)
    (hMeas : ∀ n, AEStronglyMeasurable (fun x => positiveSchatten1Sqrt (ρ n x)) μ)
    (hTrace : ∀ n x, (traceData H).trace (ρ n x).1 = 1)
    (hCovariance : ∀ g, ∀ᵐ x ∂μ,
      Tendsto (fun n => ‖(ρ n (g • x)).1 - collapseConjugateDensity (ρ n x).1 (U g x)‖)
        atTop (𝓝 0)) :
    ∃ f : Lp (Schatten2 H) 2 μ, f ≠ 0 ∧ ∀ g, inducedSchatten2L2Unitary c g f = f := by
  classical
  have hField (n : ℕ) := exists_L2_unit_root_field (μ := μ)
    (ρ n) (hMeas n) (ae_of_all μ (hTrace n))
  choose F hUnit hRep using hField
  refine exists_L2_invariant_of_almost_invariant c hT F hUnit ?_
  intro g
  let loss (n : ℕ) (x : X) := ‖(ρ n (g • x)).1 - collapseConjugateDensity (ρ n x).1 (U g x)‖
  refine tendsto_L2_defect_of_covariance_bound c g F loss 2 ?_ ?_ (hCovariance g)
  · intro n
    filter_upwards [(c.measurePreserving g).quasiMeasurePreserving.ae (hRep n), hRep n]
      with x hForward hHere
    change F n (g • x) = positiveSchatten1Sqrt (ρ n (g • x)) at hForward
    rw [hForward, hHere, hLift g x, projectiveConjugationIsometryEquiv_mk]
    change ‖positiveSchatten1Sqrt (ρ n (g • x)) -
      conjugationLinear (hsData H) (U g x) (positiveSchatten1Sqrt (ρ n x))‖ ^ 2 ≤ loss n x
    rw [← collapse_positiveSqrt_conjugation]
    exact (paper_lem_sqrt H).1 (ρ n (g • x)) (collapseConjugatePositiveDensity (ρ n x) (U g x))
  · intro n
    apply ae_of_all μ
    intro x
    let t := collapseConjugatePositiveDensity (ρ n x) (U g x)
    change ‖(ρ n (g • x)).1 - t.1‖ ≤ 2
    calc
      ‖(ρ n (g • x)).1 - t.1‖ ≤ ‖(ρ n (g • x)).1‖ + ‖t.1‖ := norm_sub_le _ _
      _ = 2 := by
        rw [collapse_positiveSchatten1_norm (ρ n (g • x)), collapse_positiveSchatten1_norm t,
          hTrace n (g • x)]
        change (1 : ℂ).re + ((traceData H).trace (collapseConjugateDensity (ρ n x).1 (U g x))).re = 2
        rw [collapseConjugateDensity_trace, hTrace n x, Complex.one_re]
        norm_num

end Papers.DixmierSpectra260926319v2.Certificate
