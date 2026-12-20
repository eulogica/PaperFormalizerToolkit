module

public import Papers.DixmierSpectra260926319v2.Certificate.CollapseNaturalAverageFields
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseS2IntertwinerCocycleBridge
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseS2ScalarPhaseDefect

/-!
# Collapse from a Borel intertwiner field on a fixed carrier

Irreducibility gives the scalar composition defect of the intertwiners.
Their projective classes give the Borel cocycle. Natural averaging then
supplies the almost-invariant vectors and the fixed-carrier conclusion.
-/

@[expose] public section

universe u v w

namespace Papers.DixmierSpectra260926319v2.Certificate

open Filter MeasureTheory TopologicalSpace
open scoped Topology
open Toolkit.Foundations.Operator.Schatten
open Toolkit.Tricks.Analysis.Normed
open CollapseS2PhaseQuotient CollapseS2L2CocyclePointwise
open CollapseS2StrongTopology CollapseS2IntertwinerCocycleBridge CollapseS2ScalarPhaseDefect

variable {D H : Type u} [NonUnitalCStarAlgebra D] [SeparableSpace D]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SecondCountableTopology H]
variable {Γ : Type v} [Group Γ] [Countable Γ] [MeasurableSpace Γ]
variable {X : Type w} [MeasurableSpace X] [MulAction Γ X]
variable {μ : Measure X} [IsProbabilityMeasure μ] [ErgodicSMul Γ X μ]

noncomputable local instance strongTopology : TopologicalSpace (H ≃ₗᵢ[ℂ] H) :=
  TopologicalSpace.induced (fun U => strongUnitaryToPointwise U) inferInstance

/-- Essential equivalence on a fixed carrier from the supplied jointly
Borel intertwiner selector and the natural averaging hypotheses. -/
theorem ae_equivalent_of_fixedCarrier_natural_averaging
    (π : X → D →⋆ₙₐ[ℂ] BoundedOperator H)
    (hIrred : ∀ x, (fixedCollapseRepresentation (π x)).IsIrreducible)
    (hBorel : ∀ a v, @Measurable X H ‹MeasurableSpace X› (borel H) (fun x => π x a v))
    (hT : DiscretePropertyT.{v, max u w} Γ)
    (hPreserving : ∀ g : Γ, MeasurePreserving (fun x : X => g • x) μ μ)
    (U : Γ × X → H ≃ₗᵢ[ℂ] H)
    (hU : @Measurable (Γ × X) (H ≃ₗᵢ[ℂ] H)
      (MeasurableSpace.prod ‹MeasurableSpace Γ› ‹MeasurableSpace X›)
      (borel (H ≃ₗᵢ[ℂ] H)) U)
    (hIntertwine : ∀ g x a, π (g • x) a = (U (g, x)).conjStarAlgEquiv (π x a))
    (e : H) (he : ‖e‖ = 1)
    (avg : ℕ → X → (Schatten1 H →L[ℂ] Schatten1 H))
    (hAvgBorel : ∀ n, @Measurable X (Schatten1 H) ‹MeasurableSpace X› (borel (Schatten1 H))
      (fun x => avg n x (collapseRankOneDensity e)))
    (hPositive : ∀ n x, 0 ≤ (traceData H).toOperator (avg n x (collapseRankOneDensity e)))
    (hTrace : ∀ n x, (traceData H).trace (avg n x (collapseRankOneDensity e)) =
      (traceData H).trace (collapseRankOneDensity e))
    (hNatural : ∀ g n x,
      avg n (g • x) (collapseConjugateDensity (collapseRankOneDensity e) (U (g, x))) =
        collapseConjugateDensity (avg n x (collapseRankOneDensity e)) (U (g, x)))
    (hMix : ∀ x v w, ‖v‖ = 1 → ‖w‖ = 1 →
      Tendsto (fun n => ‖avg n x (collapseRankOneDensity v - collapseRankOneDensity w)‖)
        atTop (𝓝 0)) :
    ∃ x₀, ∀ᵐ x ∂μ, ∃ W : H ≃ₗᵢ[ℂ] H,
      ∀ (a : D) (v : H), W (π x a v) = π x₀ a (W v) := by
  let p (x : X) : IrreducibleRepresentation D :=
    ⟨fixedCollapseRepresentation (π x), hIrred x⟩
  have hLinear (g : Γ) (x : X) (a : D) (v : H) :
      U (g, x) (π x a v) = π (g • x) a (U (g, x) v) := by
    rw [hIntertwine g x a, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
      LinearIsometryEquiv.symm_apply_apply]
  have he₀ : e ≠ 0 := norm_ne_zero_iff.mp (he.trans_ne one_ne_zero)
  have hPhase (g h : Γ) (x : X) :
      scalarPhaseRel (U (g * h, x)) (U (g, h • x) * U (h, x)) := by
    have hW : ∀ a v, U (g * h, x) (π x a v) = π (g • (h • x)) a (U (g * h, x) v) := by
      intro a v
      simpa only [mul_smul] using hLinear (g * h) x a v
    exact exists_unit_scalar_for_composite_intertwiners
      (p x) (p (h • x)) (p (g • (h • x))) (U (g, h • x)) (U (h, x)) (U (g * h, x))
      (hLinear g (h • x)) (hLinear h x) hW e he₀
  let c := borelProjectiveCocycleOfIntertwinerField U hU hPreserving hPhase
  obtain ⟨ρ, _, hMeas, hTraceOne, hCovariance⟩ :=
    exists_natural_average_fields (μ := μ) e he (fun g x => U (g, x)) avg
      hAvgBorel hPositive hTrace hNatural hMix
  exact ae_equivalent_of_fixedCarrier_trace_norm_covariance π hIrred hBorel c hT
    (fun g x => U (g, x)) (fun _ _ => rfl) hIntertwine ρ hMeas hTraceOne
    (fun g => ae_of_all μ (hCovariance g))

end Papers.DixmierSpectra260926319v2.Certificate
