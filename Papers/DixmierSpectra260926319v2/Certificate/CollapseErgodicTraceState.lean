module

public import Papers.DixmierSpectra260926319v2.Certificate.CommonState
public import Mathlib.Dynamics.Ergodic.Action.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.Tactic.Choose

/-!
# The ergodic common-state step of the collapse proof

Evaluate the invariant state field on a dense sequence. Ergodicity gives
one essential value at each coordinate. A countable intersection of
full-measure events and continuity identify all evaluation maps with the
same state. The trace realizations of this state then give equivalence
by the checked common-state theorem.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open Set Filter Function MeasureTheory TopologicalSpace
open scoped Topology
open Toolkit.Foundations.Operator.Schatten
open Toolkit.Tricks.Analysis.Normed

/-- A measurable invariant map from an ergodic action to a countably
separated measurable space is essentially constant. -/
theorem ae_eq_const_of_ergodic_smul_invariant
    {G X Y : Type*} [SMul G X] [MeasurableSpace X] [MeasurableSpace Y]
    [Nonempty Y] [MeasurableSpace.CountablySeparated Y]
    {μ : Measure X} [ErgodicSMul G X μ] (f : X → Y) (hf : Measurable f)
    (hInvariant : ∀ g : G, ∀ᵐ x ∂μ, f (g • x) = f x) :
    ∃ y, ∀ᵐ x ∂μ, f x = y := by
  refine exists_eventuallyEq_const_of_forall_separating MeasurableSet ?_
  intro U hU
  refine eventuallyConst_set.mp
    (aeconst_of_forall_preimage_smul_ae_eq G (hf hU).nullMeasurableSet ?_)
  intro g
  refine ((hInvariant g).mono fun x hx => ?_).set_eq
  change f (g • x) ∈ U ↔ f x ∈ U
  rw [hx]

/-- Choose a single value from a prescribed full-measure set. The equations
on the dense coordinates suffice because each map is continuous. -/
theorem exists_common_ae_evaluations_of_ergodic_smul
    {G X A : Type*} [SMul G X] [MeasurableSpace X]
    [TopologicalSpace A] [SeparableSpace A] [Nonempty A]
    {μ : Measure X} [IsProbabilityMeasure μ] [ErgodicSMul G X μ]
    (θ : X → A → ℂ) (hContinuous : ∀ x, Continuous (θ x))
    (hMeasurable : ∀ a, Measurable (fun x => θ x a))
    (hInvariant : ∀ g : G, ∀ a, ∀ᵐ x ∂μ, θ (g • x) a = θ x a)
    (good : X → Prop) (hGood : ∀ᵐ x ∂μ, good x) :
    ∃ x₀, good x₀ ∧ ∀ᵐ x ∂μ, good x ∧ θ x = θ x₀ := by
  classical
  obtain ⟨d, hDense⟩ := exists_dense_seq A
  have hEach (n : ℕ) : ∃ c, ∀ᵐ x ∂μ, θ x (d n) = c :=
    ae_eq_const_of_ergodic_smul_invariant (G := G) (fun x => θ x (d n))
      (hMeasurable (d n)) (fun g => hInvariant g (d n))
  choose c hc using hEach
  have hAll : ∀ᵐ x ∂μ, ∀ n, θ x (d n) = c n := ae_all_iff.mpr hc
  obtain ⟨x₀, hx₀, hValues⟩ := (hGood.and hAll).exists
  refine ⟨x₀, hx₀, (hGood.and hAll).mono ?_⟩
  rintro x ⟨hx, hValuesX⟩
  refine ⟨hx, Continuous.ext_on hDense (hContinuous x) (hContinuous x₀) ?_⟩
  rintro _ ⟨n, rfl⟩
  exact (hValuesX n).trans (hValues n).symm

/-- The concluding step of the collapse argument for an invariant
continuous state field presented by normal densities. -/
theorem ae_unitarilyEquivalent_of_ergodic_trace_states
    {G X A : Type*} [SMul G X] [MeasurableSpace X]
    [NonUnitalCStarAlgebra A] [SeparableSpace A]
    {μ : Measure X} [IsProbabilityMeasure μ] [ErgodicSMul G X μ]
    (π : X → IrreducibleRepresentation A) [∀ x, SecondCountableTopology (π x).val.H]
    (density : ∀ x, Schatten1 (π x).val.H)
    (θ : X → A → ℂ) (hContinuous : ∀ x, Continuous (θ x))
    (hMeasurable : ∀ a, Measurable (fun x => θ x a))
    (hInvariant : ∀ g : G, ∀ a, ∀ᵐ x ∂μ, θ (g • x) a = θ x a)
    (hDensity : ∀ᵐ x ∂μ,
      (0 ≤ (traceData (π x).val.H).toOperator (density x)) ∧
      (traceData (π x).val.H).trace (density x) = 1 ∧
      ∀ a, (traceData (π x).val.H).trace
        ((traceData (π x).val.H).rightMultiply (density x) ((π x).val.hom a)) = θ x a) :
    ∃ x₀, ∀ᵐ x ∂μ, ∃ U : (π x).val.H ≃ₗᵢ[ℂ] (π x₀).val.H,
      ∀ (a : A) (v : (π x).val.H), U ((π x).val.hom a v) = (π x₀).val.hom a (U v) := by
  obtain ⟨x₀, ⟨hx₀Pos, hx₀Trace, hx₀State⟩, hCommon⟩ :=
    exists_common_ae_evaluations_of_ergodic_smul (G := G)
      θ hContinuous hMeasurable hInvariant _ hDensity
  refine ⟨x₀, hCommon.mono ?_⟩
  rintro x ⟨⟨hxPos, hxTrace, hxState⟩, hxEq⟩
  exact CommonState.paper_lem_common_state (π x) (π x₀) (density x) (density x₀)
    hxPos hx₀Pos hxTrace hx₀Trace (θ x₀)
    (fun a => (hxState a).trans (congrFun hxEq a)) hx₀State

end Papers.DixmierSpectra260926319v2.Certificate
