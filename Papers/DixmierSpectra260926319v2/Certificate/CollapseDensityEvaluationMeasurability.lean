module

public import Papers.DixmierSpectra260926319v2.Certificate.CollapseInvariantDensity
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseS2Schatten2SecondCountable
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

/-!
# Measurable evaluation of the invariant normal density

Strong operator measurability of a bounded-operator field lifts to its
left action on Hilbert–Schmidt vectors. First test rank-one vectors, then
take limits in their dense span, and finally approximate a varying
Hilbert–Schmidt vector by simple functions.
-/

@[expose] public section

noncomputable section

universe u w

namespace Papers.DixmierSpectra260926319v2.Certificate

open Filter MeasureTheory Set
open scoped Topology
open Toolkit.Foundations.Operator.Schatten
open CollapseS2StrongTopology CollapseS2Schatten2SecondCountable
open Papers.DixmierSpectra260926319v2.Helpers.NormalStates

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SecondCountableTopology H]
variable {X : Type w} [MeasurableSpace X]

private theorem measurable_apply_of_dense_span
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (L : X → E →L[ℂ] E) (S : Set E)
    (hDense : Dense (Submodule.span ℂ S : Set E))
    (hS : ∀ T ∈ S, Measurable (fun x => L x T))
    (T : E) : Measurable (fun x => L x T) := by
  have hSpan (V : E) (hV : V ∈ Submodule.span ℂ S) : Measurable (fun x => L x V) := by
    induction hV using Submodule.span_induction with
    | mem V hV => exact hS V hV
    | zero =>
      simpa only [map_zero] using (measurable_const : Measurable (fun _ : X => (0 : E)))
    | add V W _ _ hV hW =>
      have h : Measurable (fun x => L x V + L x W) :=
        Measurable.fun_add (M := E) hV hW
      simpa only [map_add] using h
    | smul c V _ hV =>
      have h : Measurable (fun x => c • L x V) := hV.const_smul c
      simpa only [map_smul] using h
  obtain ⟨q, hq, hLimit⟩ := mem_closure_iff_seq_limit.mp (hDense T)
  refine measurable_of_tendsto_metrizable (fun n => hSpan (q n) (hq n)) ?_
  exact tendsto_pi_nhds.mpr (fun x => ((L x).continuous.tendsto T).comp hLimit)

local instance schattenBorel : MeasurableSpace (Schatten2 H) := borel _
local instance schattenBorelSpace : BorelSpace (Schatten2 H) := ⟨rfl⟩
local instance schattenSecondCountable : SecondCountableTopology (Schatten2 H) :=
  secondCountable_schatten2

variable [MeasurableSpace H] [BorelSpace H]

set_option maxHeartbeats 1000000 in
-- The canonical Schatten structures require additional reduction in the rank-one specialization.
/-- A strongly measurable field of operator actions acts measurably on
each fixed Hilbert–Schmidt operator. -/
theorem collapse_measurable_leftMultiply_const
    (A : X → BoundedOperator H) (hA : ∀ v, Measurable (fun x => A x v))
    (S : Schatten2 H) : Measurable (fun x => (hsData H).leftMultiply (A x) S) := by
  let L (x : X) : Schatten2 H →L[ℂ] Schatten2 H := leftMultiplyContinuous (hsData H) (A x)
  let rankOne : H × H → Schatten2 H := hsRankOneMap (hsData H)
  have hRankOneContinuous : Continuous rankOne := continuous_hsRankOneMap (hsData H)
  have hRankOneMeasurable : Measurable rankOne := hRankOneContinuous.measurable
  have hDense : Dense (Submodule.span ℂ (Set.range rankOne) : Set (Schatten2 H)) :=
    hsRankOne_span_dense (hsData H)
  have hRankOneTest (T : Schatten2 H) (hT : T ∈ Set.range rankOne) :
      Measurable (fun x => L x T) := by
    obtain ⟨⟨v, z⟩, rfl⟩ := hT
    have hPair : Measurable (fun x : X => (A x v, z)) :=
      (hA v).prodMk (measurable_const : Measurable (fun _ : X => z))
    have hEq : (fun x : X => L x (rankOne (v, z))) = fun x => rankOne (A x v, z) := by
      funext x
      change (hsData H).leftMultiply (A x) (hsRankOne (hsData H) v z) =
        hsRankOne (hsData H) (A x v) z
      exact leftMultiply_hsRankOne (hsData H) (A x) v z
    rw [hEq]
    exact hRankOneMeasurable.comp hPair
  exact measurable_apply_of_dense_span (E := Schatten2 H) L (Set.range rankOne)
    hDense hRankOneTest S

/-- A strongly measurable Hilbert–Schmidt field can vary with the
operator field. Simple functions reduce the claim to the fixed case. -/
theorem collapse_measurable_leftMultiply
    (A : X → BoundedOperator H) (hA : ∀ v, Measurable (fun x => A x v))
    (G : X → Schatten2 H) (hG : StronglyMeasurable G) :
    Measurable (fun x => (hsData H).leftMultiply (A x) (G x)) := by
  have hSimple (n : ℕ) : Measurable (fun x => (hsData H).leftMultiply (A x) (hG.approx n x)) := by
    intro s hs
    exact SimpleFunc.measurableSet_cut
      (fun x T => (hsData H).leftMultiply (A x) T ∈ s) (hG.approx n)
      (fun T => collapse_measurable_leftMultiply_const A hA T hs)
  refine measurable_of_tendsto_metrizable hSimple ?_
  apply tendsto_pi_nhds.mpr
  intro x
  exact ((leftMultiplyContinuous (hsData H) (A x)).continuous.tendsto (G x)).comp
    (hG.tendsto_approx x)

private theorem collapse_HS_adjoint_adjoint (s : Schatten2 H) :
    (hsData H).adjoint ((hsData H).adjoint s) = s := by
  apply (hsData H).injective
  rw [(hsData H).adjoint_operator, (hsData H).adjoint_operator, star_star]

private theorem collapse_HS_adjoint_sub (s t : Schatten2 H) :
    (hsData H).adjoint (s - t) = (hsData H).adjoint s - (hsData H).adjoint t := by
  apply (hsData H).injective
  rw [(hsData H).adjoint_operator, map_sub, map_sub, (hsData H).adjoint_operator,
    (hsData H).adjoint_operator, star_sub]

private theorem collapse_HS_adjoint_norm (s : Schatten2 H) :
    ‖(hsData H).adjoint s‖ = ‖s‖ := by
  let t := (hsData H).adjoint s
  have hInner : inner ℂ t t = inner ℂ s s := by
    calc
      inner ℂ t t = (traceData H).trace ((traceData H).product ((hsData H).adjoint t) t) :=
        (traceData H).hilbertSchmidt_inner_trace t t
      _ = (traceData H).trace ((traceData H).product s t) := by
        rw [show (hsData H).adjoint t = s from collapse_HS_adjoint_adjoint s]
      _ = (traceData H).trace ((traceData H).product t s) :=
        (traceData H).trace_product_cyclic s t
      _ = inner ℂ s s := ((traceData H).hilbertSchmidt_inner_trace s s).symm
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  calc
    ‖t‖ ^ 2 = RCLike.re (inner ℂ t t) := InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) t
    _ = RCLike.re (inner ℂ s s) := congrArg (RCLike.re : ℂ → ℝ) hInner
    _ = ‖s‖ ^ 2 := (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) s).symm

private theorem collapse_HS_adjoint_continuous :
    Continuous ((hsData H).adjoint : Schatten2 H → Schatten2 H) := by
  apply Isometry.continuous
  refine Isometry.of_dist_eq (fun s t => ?_)
  rw [dist_eq_norm, dist_eq_norm, ← collapse_HS_adjoint_sub, collapse_HS_adjoint_norm]

/-- Read the normal state through its Hilbert–Schmidt matrix coefficient.
For each observable, Borel strong-operator columns suffice. -/
theorem collapse_measurable_density_evaluation
    (A : X → BoundedOperator H) (hA : ∀ v, Measurable (fun x => A x v))
    (F : X → Schatten2 H) (hF : Measurable F) :
    Measurable (fun x => (traceData H).trace
      ((traceData H).rightMultiply (collapseDensityOfS2 (F x)) (A x))) := by
  let G (x : X) := (hsData H).adjoint (collapseNormalizeS2 (F x))
  have hScalar : Measurable (fun x => (‖F x‖ : ℂ)⁻¹) :=
    (Complex.continuous_ofReal.measurable.comp hF.norm).inv
  have hG : Measurable G :=
    collapse_HS_adjoint_continuous.measurable.comp (hScalar.smul hF)
  have hEq : (fun x => (traceData H).trace
        ((traceData H).rightMultiply (collapseDensityOfS2 (F x)) (A x))) =
      fun x => inner ℂ (G x) ((hsData H).leftMultiply (A x) (G x)) := by
    funext x
    exact collapseDensityOfS2_functional (F x) (A x)
  rw [hEq]
  exact hG.inner (collapse_measurable_leftMultiply A hA G hG.stronglyMeasurable)

end Papers.DixmierSpectra260926319v2.Certificate

end
