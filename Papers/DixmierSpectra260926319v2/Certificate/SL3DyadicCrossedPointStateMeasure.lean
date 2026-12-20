module

public import Papers.DixmierSpectra260926319v2.Certificate.ReducedPointCrossedPureState
public import Papers.DixmierSpectra260926319v2.Certificate.SL3DyadicPushforwardCARCollapse

/-!
# The point-state Haar measure for simple separation

Use the actual regular crossed-product point states as the orbit
reduction. Their weak-star continuous injective map is a measurable
embedding, so the Haar pushforward has the two measure properties.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open MeasureTheory TopologicalSpace
open Toolkit.Tricks.Analysis.Normed

local notation "K" => SL3DyadicCompletion
local notation "Γ" => SL3Integer

local instance sl3DyadicCrossedPointStateMeasureCompletionMeasurableSpace : MeasurableSpace K := borel K
local instance sl3DyadicCrossedPointStateMeasureCompletionBorelSpace : BorelSpace K := ⟨rfl⟩

noncomputable local instance sl3DyadicCrossedPointStateMeasureAction : MulAction Γ K :=
  compactDenseTranslationAction sl3DyadicCompletionMap

local instance sl3DyadicCrossedPointStateMeasureContinuousAction : ContinuousConstSMul Γ K where
  continuous_const_smul g := by
    change Continuous (fun x : K => sl3DyadicCompletionMap g * x)
    exact continuous_const.mul continuous_id

local notation "B" => ReducedPointCrossedProduct Γ K
local notation "PureB" => {p : WeakDual ℂ B // IsPureState p}
local notation "PureCAR" => {p : WeakDual ℂ CARAlgebra // IsPureState p}

noncomputable local instance sl3DyadicCrossedPointStateMeasureCrossedProductMeasurableSpace : MeasurableSpace (WeakDual ℂ B) := borel _
local instance sl3DyadicCrossedPointStateMeasureCrossedProductBorelSpace : BorelSpace (WeakDual ℂ B) := ⟨rfl⟩

set_option maxHeartbeats 1800000 in
/-- The pushforward of dyadic Haar measure by the point-state map has
null GNS classes and collapses every Borel homomorphism into CAR pure states. -/
theorem sl3Dyadic_crossedPointState_measure
    [MeasurableSpace PureCAR] [BorelSpace PureCAR] :
    ∃ i : K → PureB, MeasurableEmbedding i ∧
      (∀ x y, pureStateGNSEquivalent (i x) (i y) ↔ y ∈ MulAction.orbit Γ x) ∧
      let ν := (compactNormalizedHaar K).map i
      (∀ p : PureB, ν {q | pureStateGNSEquivalent q p} = 0) ∧
        ∀ (f : PureB → PureCAR), Measurable f →
          (∀ p q, pureStateGNSEquivalent p q → pureStateGNSEquivalent (f p) (f q)) →
          ∃ p, ∀ᵐ q ∂ν, pureStateGNSEquivalent (f q) p := by
  classical
  obtain ⟨hFree, _, _, _, _, _, _, _⟩ := sl3DyadicCompactAction
  let i (x : K) : PureB := reducedPointCrossedPureState x (fun g => hFree g x)
  have hContinuous : Continuous i :=
    continuous_reducedPointCrossedPureState (fun x g => hFree g x)
  have hInjective : Function.Injective i :=
    injective_reducedPointCrossedPureState (fun x g => hFree g x)
  have hEmbedding : MeasurableEmbedding i :=
    (hContinuous.isClosedEmbedding hInjective).measurableEmbedding
  have hOrbit (x y : K) : pureStateGNSEquivalent (i x) (i y) ↔ y ∈ MulAction.orbit Γ x :=
    reducedPointCrossedPureState_gnsEquivalent_iff_orbit x y
      (fun g => hFree g x) (fun g => hFree g y)
  refine ⟨i, hEmbedding, hOrbit, ?_⟩
  exact sl3Dyadic_pushforward_car_collapse i hEmbedding pureStateGNSEquivalent
    pureStateGNSEquivalent_equivalence hOrbit

end Papers.DixmierSpectra260926319v2.Certificate
