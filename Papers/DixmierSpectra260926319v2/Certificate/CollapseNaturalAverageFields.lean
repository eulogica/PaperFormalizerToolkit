module

public import Papers.DixmierSpectra260926319v2.Certificate.CollapseFixedCarrierEndpoint

/-!
# Natural averaging supplies the trace-one fields

Start with the rank-one projection on a unit vector. Positivity and trace
preservation give the normalized fields. Naturality moves the conjugated
projection into the same representation, where coalescence applies.
-/

@[expose] public section

universe u v w

namespace Papers.DixmierSpectra260926319v2.Certificate

open Filter MeasureTheory
open scoped Topology
open Toolkit.Foundations.Operator.Schatten
open CollapseS2Conjugation CollapseS2StrongContinuity CollapseS2Schatten2SecondCountable
open CollapseS2PhaseQuotient CollapseS2L2CocyclePointwise
open Papers.DixmierSpectra260926319v2.Helpers.NormalStates

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SecondCountableTopology H]

/-- The trace-class rank-one density defined using the Hilbert–Schmidt
rank-one vector. For a unit vector it represents the rank-one projection. -/
noncomputable def collapseRankOneDensity (e : H) : Schatten1 H :=
  collapseDensityOfS2 (hsRankOne (hsData H) e e)

theorem collapseRankOneDensity_nonneg (e : H) :
    0 ≤ (traceData H).toOperator (collapseRankOneDensity e) :=
  collapseDensityOfS2_nonneg _

theorem collapseRankOneDensity_trace {e : H} (he : ‖e‖ = 1) :
    (traceData H).trace (collapseRankOneDensity e) = 1 := by
  apply collapseDensityOfS2_trace
  apply norm_ne_zero_iff.mp
  rw [hsRankOne_norm, he, mul_one]
  exact one_ne_zero

theorem collapseRankOneDensity_operator {e : H} (he : ‖e‖ = 1) :
    (traceData H).toOperator (collapseRankOneDensity e) = InnerProductSpace.rankOne ℂ e e := by
  let s := hsRankOne (hsData H) e e
  have hNorm : ‖s‖ = 1 := by
    change ‖hsRankOne (hsData H) e e‖ = 1
    rw [hsRankOne_norm, he, mul_one]
  have hNormed : collapseNormalizeS2 s = s := by
    rw [collapseNormalizeS2, hNorm, Complex.ofReal_one, inv_one, one_smul]
  change (traceData H).toOperator (collapseDensityOfS2 s) = _
  rw [collapseDensityOfS2, hNormed, (traceData H).product_operator, (hsData H).adjoint_operator]
  change star ((hsData H).toOperator s) * (hsData H).toOperator s = _
  rw [show (hsData H).toOperator s = InnerProductSpace.rankOne ℂ e e from
    hsRankOne_operator (hsData H) e e]
  have hProj := InnerProductSpace.isStarProjection_rankOne_self (𝕜 := ℂ) he
  rw [hProj.isSelfAdjoint.star_eq]
  exact hProj.isIdempotentElem

theorem collapseRankOneDensity_conjugation (e : H) (U : H ≃ₗᵢ[ℂ] H) :
    collapseRankOneDensity (U e) = collapseConjugateDensity (collapseRankOneDensity e) U := by
  unfold collapseRankOneDensity
  rw [← conjugationLinear_hsRankOne, collapseDensityOfS2_conjugation]

variable {Γ : Type v} [Group Γ]
variable {X : Type w} [MeasurableSpace X] [MulAction Γ X]
variable {μ : Measure X} [IsProbabilityMeasure μ]

noncomputable local instance averageTraceBorel : MeasurableSpace (Schatten1 H) := borel _
local instance averageTraceBorelSpace : BorelSpace (Schatten1 H) := ⟨rfl⟩
noncomputable local instance averageSchattenBorel : MeasurableSpace (Schatten2 H) := borel _
local instance averageSchattenBorelSpace : BorelSpace (Schatten2 H) := ⟨rfl⟩
local instance averageSchattenSecondCountable : SecondCountableTopology (Schatten2 H) :=
  secondCountable_schatten2

/-- The conditions induced by the natural averaging maps on a fixed
representation field give measurable roots of trace-one densities and
the required trace-norm covariance limit. -/
theorem exists_natural_average_fields
    (e : H) (he : ‖e‖ = 1) (U : Γ → X → H ≃ₗᵢ[ℂ] H)
    (avg : ℕ → X → (Schatten1 H →L[ℂ] Schatten1 H))
    (hBorel : ∀ n, Measurable (fun x => avg n x (collapseRankOneDensity e)))
    (hPositive : ∀ n x, 0 ≤ (traceData H).toOperator (avg n x (collapseRankOneDensity e)))
    (hTrace : ∀ n x, (traceData H).trace (avg n x (collapseRankOneDensity e)) =
      (traceData H).trace (collapseRankOneDensity e))
    (hNatural : ∀ g n x,
      avg n (g • x) (collapseConjugateDensity (collapseRankOneDensity e) (U g x)) =
        collapseConjugateDensity (avg n x (collapseRankOneDensity e)) (U g x))
    (hMix : ∀ x v w, ‖v‖ = 1 → ‖w‖ = 1 →
      Tendsto (fun n => ‖avg n x (collapseRankOneDensity v - collapseRankOneDensity w)‖)
        atTop (𝓝 0)) :
    ∃ ρ : ℕ → X → PositiveSchatten1 H,
      (∀ n x, (ρ n x).1 = avg n x (collapseRankOneDensity e)) ∧
      (∀ n, AEStronglyMeasurable (fun x => positiveSchatten1Sqrt (ρ n x)) μ) ∧
      (∀ n x, (traceData H).trace (ρ n x).1 = 1) ∧
      ∀ g x, Tendsto
        (fun n => ‖(ρ n (g • x)).1 - collapseConjugateDensity (ρ n x).1 (U g x)‖)
        atTop (𝓝 0) := by
  let ρ (n : ℕ) (x : X) : PositiveSchatten1 H :=
    ⟨avg n x (collapseRankOneDensity e), hPositive n x⟩
  refine ⟨ρ, fun _ _ => rfl, ?_, ?_, ?_⟩
  · intro n
    have hMeas : Measurable (ρ n) := (hBorel n).subtype_mk
    exact ((continuous_positiveSchatten1Sqrt.measurable.comp hMeas).stronglyMeasurable).aestronglyMeasurable
  · intro n x
    exact (hTrace n x).trans (collapseRankOneDensity_trace he)
  · intro g x
    have hEq (n : ℕ) : (ρ n (g • x)).1 - collapseConjugateDensity (ρ n x).1 (U g x) =
        avg n (g • x) (collapseRankOneDensity e - collapseRankOneDensity (U g x e)) := by
      change avg n (g • x) (collapseRankOneDensity e) -
        collapseConjugateDensity (avg n x (collapseRankOneDensity e)) (U g x) = _
      rw [← hNatural g n x, collapseRankOneDensity_conjugation e (U g x), map_sub]
    have heU : ‖U g x e‖ = 1 := ((U g x).norm_map e).trans he
    simpa only [hEq] using hMix (g • x) e (U g x e) he heU

end Papers.DixmierSpectra260926319v2.Certificate
