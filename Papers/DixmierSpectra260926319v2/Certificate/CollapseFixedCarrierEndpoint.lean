module

public import Papers.DixmierSpectra260926319v2.Certificate.CollapseL2InvariantVector
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseL2RootCovariance
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseDensityEvaluationMeasurability

/-!
# Essential unitary equivalence on a fixed carrier

For a fixed Hilbert space, assemble the invariant vector, measurable
normal-state field, and ergodic common-state argument. The input is a
Borel operator field and the compatible intertwiner and positive trace-one
fields with trace-norm covariance error tending to zero.
-/

@[expose] public section

universe u v w

namespace Papers.DixmierSpectra260926319v2.Certificate

open Filter MeasureTheory TopologicalSpace
open scoped Topology ENNReal MeasureTheory
open Toolkit.Foundations.Operator.Schatten
open Toolkit.Tricks.Analysis.Normed
open CollapseS2Conjugation CollapseS2PhaseQuotient CollapseS2PhaseQuotientGroup
open CollapseS2L2CocyclePointwise CollapseS2L2LinearAction
open Papers.DixmierSpectra260926319v2.Helpers.NormalStates

variable {D H : Type u} [NonUnitalCStarAlgebra D] [SeparableSpace D]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SecondCountableTopology H]

/-- Regard a fixed-carrier algebra homomorphism as a Hilbert representation. -/
abbrev fixedCollapseRepresentation (π : D →⋆ₙₐ[ℂ] BoundedOperator H) :
    HilbertRepresentation D where
  H := H
  hom := π
  continuous_hom := by
    letI := NonUnitalStarAlgHom.instContinuousLinearMapClassComplex
      (F := D →⋆ₙₐ[ℂ] BoundedOperator H)
    exact map_continuous π

variable {Γ : Type v} [Group Γ] [Countable Γ]
variable {X : Type w} [MeasurableSpace X] [MulAction Γ X]
variable {μ : Measure X} [IsProbabilityMeasure μ] [ErgodicSMul Γ X μ]

local instance carrierBorel : MeasurableSpace H := borel H
local instance carrierBorelSpace : BorelSpace H := ⟨rfl⟩
noncomputable local instance fixedCarrierSchattenBorel : MeasurableSpace (Schatten2 H) := borel _
local instance fixedCarrierSchattenBorelSpace : BorelSpace (Schatten2 H) := ⟨rfl⟩

/-- A nonzero invariant L² vector for the projective cocycle gives a common
normal state and hence almost-everywhere equivalence. -/
theorem ae_equivalent_of_fixedCarrier_L2_invariant
    (π : X → D →⋆ₙₐ[ℂ] BoundedOperator H)
    (hIrred : ∀ x, (fixedCollapseRepresentation (π x)).IsIrreducible)
    (hBorel : ∀ a v, Measurable (fun x => π x a v))
    (c : BorelProjectiveCocycle (H := H) (Γ := Γ) (X := X) μ)
    (U : Γ → X → (H ≃ₗᵢ[ℂ] H))
    (hLift : ∀ g x, c.value g x = Quotient.mk (scalarPhaseSetoid (H := H)) (U g x))
    (hIntertwine : ∀ g x a, π (g • x) a = (U g x).conjStarAlgEquiv (π x a))
    (F : Lp (Schatten2 H) 2 μ) (hF : F ≠ 0)
    (hInvariant : ∀ g, inducedSchatten2L2Unitary c g F = F) :
    ∃ x₀, ∀ᵐ x ∂μ, ∃ W : H ≃ₗᵢ[ℂ] H,
      ∀ (a : D) (v : H), W (π x a v) = π x₀ a (W v) := by
  let πpack (x : X) : IrreducibleRepresentation D :=
    ⟨fixedCollapseRepresentation (π x), hIrred x⟩
  letI : ∀ x, SecondCountableTopology (πpack x).val.H := fun _ => inferInstanceAs (SecondCountableTopology H)
  let θ (x : X) (a : D) : ℂ := (traceData H).trace
    ((traceData H).rightMultiply (collapseDensityOfS2 (F x)) (π x a))
  have hContinuous (x : X) : Continuous (θ x) := by
    let G := (hsData H).adjoint (collapseNormalizeS2 (F x))
    let L := leftS2Representation (πpack x) (hsData H) (traceData H)
    have hθ : θ x = fun a => inner ℂ G (L a G) := by
      funext a
      exact collapseDensityOfS2_functional (F x) (π x a)
    rw [hθ]
    letI := NonUnitalStarAlgHom.instContinuousLinearMapClassComplex
      (F := D →⋆ₙₐ[ℂ] (Schatten2 H →L[ℂ] Schatten2 H))
    have hL : Continuous L := map_continuous L
    exact continuous_const.inner (hL.clm_apply continuous_const)
  have hFMeas : Measurable (fun x => F x) :=
    (AEEqFun.stronglyMeasurable (F : X →ₘ[μ] Schatten2 H)).measurable
  have hMeasurable (a : D) : Measurable (fun x => θ x a) :=
    collapse_measurable_density_evaluation (fun x => π x a) (hBorel a) _ hFMeas
  have hCovariant (g : Γ) (a : D) : ∀ᵐ x ∂μ, θ (g • x) a = θ x a := by
    filter_upwards [ae_forward_covariance_of_L2_invariant c F hInvariant g] with x hx
    rw [hLift g x, projectiveConjugationIsometryEquiv_mk] at hx
    change F (g • x) = conjugationLinear (hsData H) (U g x) (F x) at hx
    change (traceData H).trace
      ((traceData H).rightMultiply (collapseDensityOfS2 (F (g • x))) (π (g • x) a)) = θ x a
    rw [hx, hIntertwine g x a]
    exact collapseDensityOfS2_covariant_evaluation (F x) (U g x) (π x a)
  obtain ⟨t, ht, hNorm⟩ :=
    ae_simultaneous_covariance_and_positive_norm_of_L2_invariant c F hF hInvariant
  have hGood : ∀ᵐ x ∂μ, (0 ≤ (traceData H).toOperator (collapseDensityOfS2 (F x))) ∧
      (traceData H).trace (collapseDensityOfS2 (F x)) = 1 ∧
      ∀ a, (traceData H).trace
        ((traceData H).rightMultiply (collapseDensityOfS2 (F x)) (π x a)) = θ x a := by
    filter_upwards [hNorm] with x hx
    have hNonzero : F x ≠ 0 := norm_ne_zero_iff.mp (hx.1.trans_ne (ne_of_gt ht))
    exact ⟨collapseDensityOfS2_nonneg (F x), collapseDensityOfS2_trace hNonzero, fun _ => rfl⟩
  exact ae_unitarilyEquivalent_of_ergodic_trace_states (G := Γ)
    πpack (fun x => collapseDensityOfS2 (F x)) θ hContinuous hMeasurable hCovariant hGood

/-- The fixed-carrier collapse conclusion from the trace-norm covariance
limit for the averaging fields and the compatible Borel cocycle. -/
theorem ae_equivalent_of_fixedCarrier_trace_norm_covariance
    (π : X → D →⋆ₙₐ[ℂ] BoundedOperator H)
    (hIrred : ∀ x, (fixedCollapseRepresentation (π x)).IsIrreducible)
    (hBorel : ∀ a v, Measurable (fun x => π x a v))
    (c : BorelProjectiveCocycle (H := H) (Γ := Γ) (X := X) μ)
    (hT : DiscretePropertyT.{v, max u w} Γ)
    (U : Γ → X → (H ≃ₗᵢ[ℂ] H))
    (hLift : ∀ g x, c.value g x = Quotient.mk (scalarPhaseSetoid (H := H)) (U g x))
    (hIntertwine : ∀ g x a, π (g • x) a = (U g x).conjStarAlgEquiv (π x a))
    (ρ : ℕ → X → PositiveSchatten1 H)
    (hMeas : ∀ n, AEStronglyMeasurable (fun x => positiveSchatten1Sqrt (ρ n x)) μ)
    (hTrace : ∀ n x, (traceData H).trace (ρ n x).1 = 1)
    (hCovariance : ∀ g, ∀ᵐ x ∂μ,
      Tendsto (fun n => ‖(ρ n (g • x)).1 - collapseConjugateDensity (ρ n x).1 (U g x)‖)
        atTop (𝓝 0)) :
    ∃ x₀, ∀ᵐ x ∂μ, ∃ W : H ≃ₗᵢ[ℂ] H,
      ∀ (a : D) (v : H), W (π x a v) = π x₀ a (W v) := by
  obtain ⟨f, hf, hInvariant⟩ :=
    exists_L2_invariant_of_trace_norm_covariance c hT U hLift ρ hMeas hTrace hCovariance
  exact ae_equivalent_of_fixedCarrier_L2_invariant π hIrred hBorel c U hLift hIntertwine f hf hInvariant

end Papers.DixmierSpectra260926319v2.Certificate
