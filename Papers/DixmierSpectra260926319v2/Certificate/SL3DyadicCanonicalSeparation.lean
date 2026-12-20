module

public import Papers.DixmierSpectra260926319v2.Certificate.SL3DyadicStrictSpectrumComparison

/-!
# The canonical probability in the simple-separation theorem

Name the point-state map and its Haar pushforward so that the spectrum
comparison and the three measure clauses have one explicit endpoint.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open MeasureTheory TopologicalSpace Set
open Toolkit.Tricks.Analysis.Normed

local notation "K" => SL3DyadicCompletion
local notation "Γ" => SL3Integer

local instance canonicalSeparationCompletionMeasurableSpace : MeasurableSpace K := borel K
local instance canonicalSeparationCompletionBorelSpace : BorelSpace K := ⟨rfl⟩

noncomputable local instance canonicalSeparationAction : MulAction Γ K :=
  compactDenseTranslationAction sl3DyadicCompletionMap

local instance canonicalSeparationContinuousAction : ContinuousConstSMul Γ K where
  continuous_const_smul g := by
    change Continuous (fun x : K => sl3DyadicCompletionMap g * x)
    exact continuous_const.mul continuous_id

local notation "B" => ReducedPointCrossedProduct Γ K
local notation "PureB" => {p : WeakDual ℂ B // IsPureState p}
local notation "PureCAR" => {p : WeakDual ℂ CARAlgebra // IsPureState p}

noncomputable local instance canonicalSeparationCrossedMeasurableSpace :
    MeasurableSpace (WeakDual ℂ B) := borel _
local instance canonicalSeparationCrossedBorelSpace : BorelSpace (WeakDual ℂ B) := ⟨rfl⟩

noncomputable local instance canonicalSeparationCARMeasurableSpace :
    MeasurableSpace (WeakDual ℂ CARAlgebra) := borel _
local instance canonicalSeparationCARBorelSpace : BorelSpace (WeakDual ℂ CARAlgebra) := ⟨rfl⟩

/-- The identity-vector pure state at a point of the dyadic completion. -/
noncomputable def sl3DyadicPointPureState (x : K) : PureB := by
  classical
  exact reducedPointCrossedPureState x (fun g => sl3DyadicCompactAction.1 g x)

set_option maxHeartbeats 1200000 in
theorem sl3DyadicPointPureState_apply (x : K) (b : B) :
    (sl3DyadicPointPureState x).val b = reducedPointCrossedExpectation b x := by
  classical
  exact reducedPointCrossedPureState_apply x (fun g => sl3DyadicCompactAction.1 g x) b

set_option maxHeartbeats 1200000 in
theorem sl3DyadicPointPureState_measurableEmbedding :
    MeasurableEmbedding sl3DyadicPointPureState := by
  classical
  have hContinuous : Continuous sl3DyadicPointPureState :=
    continuous_reducedPointCrossedPureState (fun x g => sl3DyadicCompactAction.1 g x)
  have hInjective : Function.Injective sl3DyadicPointPureState :=
    injective_reducedPointCrossedPureState (fun x g => sl3DyadicCompactAction.1 g x)
  exact (hContinuous.isClosedEmbedding hInjective).measurableEmbedding

set_option maxHeartbeats 1200000 in
theorem sl3DyadicPointPureState_gnsEquivalent_iff_orbit (x y : K) :
    pureStateGNSEquivalent (sl3DyadicPointPureState x) (sl3DyadicPointPureState y) ↔
      y ∈ MulAction.orbit Γ x := by
  classical
  exact reducedPointCrossedPureState_gnsEquivalent_iff_orbit x y
    (fun g => sl3DyadicCompactAction.1 g x) (fun g => sl3DyadicCompactAction.1 g y)

/-- The fixed probability used in the simple-separation theorem. -/
noncomputable def sl3DyadicPointMeasure : Measure PureB :=
  (compactNormalizedHaar K).map sl3DyadicPointPureState

set_option maxHeartbeats 2400000 in
/-- Strict comparison together with all three clauses for the canonical measure. -/
theorem sl3Dyadic_canonical_simple_separation :
    StrictBorelReduces (GNSCodeUnitaryEquivalent (A := CARAlgebra))
      (GNSCodeUnitaryEquivalent (A := B)) ∧
    IsProbabilityMeasure sl3DyadicPointMeasure ∧
    (∀ p : PureB, sl3DyadicPointMeasure {q | pureStateGNSEquivalent q p} = 0) ∧
    (∀ (f : PureB → PureCAR), Measurable f →
      (∀ p q, pureStateGNSEquivalent p q → pureStateGNSEquivalent (f p) (f q)) →
      ∃ p, ∀ᵐ q ∂sl3DyadicPointMeasure, pureStateGNSEquivalent (f q) p) ∧
    (∀ (D : Set PureB), MeasurableSet D → 0 < sl3DyadicPointMeasure D →
      ∀ (f : D → PureCAR), Measurable f →
        (∀ p q : D, pureStateGNSEquivalent (p : PureB) (q : PureB) →
          pureStateGNSEquivalent (f p) (f q)) →
        ∃ p, ∀ᵐ q : D ∂sl3DyadicPointMeasure.comap (Subtype.val : D → PureB),
          pureStateGNSEquivalent (f q) p) := by
  letI : IsProbabilityMeasure (compactNormalizedHaar K) := compactNormalizedHaar_isProbabilityMeasure
  have hProb : IsProbabilityMeasure sl3DyadicPointMeasure :=
    (compactNormalizedHaar K).isProbabilityMeasure_map
      sl3DyadicPointPureState_measurableEmbedding.measurable.aemeasurable
  obtain ⟨hNull, hCollapse⟩ := sl3Dyadic_pushforward_car_collapse sl3DyadicPointPureState
    sl3DyadicPointPureState_measurableEmbedding pureStateGNSEquivalent
    pureStateGNSEquivalent_equivalence sl3DyadicPointPureState_gnsEquivalent_iff_orbit
  refine ⟨sl3Dyadic_strict_spectrum, hProb, hNull, hCollapse, ?_⟩
  intro D hD hPos f hf hHom
  exact sl3Dyadic_pushforward_car_collapse_on_positive_restriction sl3DyadicPointPureState
    sl3DyadicPointPureState_measurableEmbedding pureStateGNSEquivalent
    sl3DyadicPointPureState_gnsEquivalent_iff_orbit hD hPos f hf hHom

end Papers.DixmierSpectra260926319v2.Certificate
