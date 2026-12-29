module

public import Papers.DixmierSpectra260926319v2.Certificate.CollapseAveragingPureStateOrbit
public import Papers.DixmierSpectra260926319v2.Certificate.CollapsingMeasure
public import Papers.DixmierSpectra260926319v2.Certificate.PositiveRestrictionsCollapse
public import Papers.DixmierSpectra260926319v2.Certificate.ReducedPointCrossedPureState
public import Papers.DixmierSpectra260926319v2.Certificate.SL3DyadicCompactAction

/-!
# The collapsing measure of the dyadic action

Let K be the closure of SL₃(ℤ) in the product of the groups SL₃(ℤ/2ⁿ). The Haar probability of K
collapses the orbit relation of SL₃(ℤ) to the equivalence of irreducible representations of every
separable unital C*-algebra that has an averaging. The point states of the reduced crossed product
B = C(K) ⋊ SL₃(ℤ) carry this measure to the pure states of B.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open MeasureTheory TopologicalSpace Set
open Toolkit.Tricks.Analysis.Normed
open PositiveRestrictions

universe u

local notation "K" => SL3DyadicCompletion
local notation "Γ" => SL3Integer

local instance sl3DyadicCollapseMeasurableSpace : MeasurableSpace K := borel K
local instance sl3DyadicCollapseBorelSpace : BorelSpace K := ⟨rfl⟩
local instance sl3DyadicCollapseGroupMeasurableSpace : MeasurableSpace Γ := ⊤
local instance sl3DyadicCollapseGroupDiscrete : DiscreteMeasurableSpace Γ := ⟨fun _ ↦ trivial⟩
local instance sl3DyadicCollapseGroupCountable : Countable Γ := by
  change Countable {M : Matrix (Fin 3) (Fin 3) ℤ // M.det = 1}
  let _ : Countable (Matrix (Fin 3) (Fin 3) ℤ) :=
    inferInstanceAs (Countable (Fin 3 → Fin 3 → ℤ))
  infer_instance

noncomputable local instance sl3DyadicCollapseAction : MulAction Γ K :=
  compactDenseTranslationAction sl3DyadicCompletionMap

local instance sl3DyadicCollapseContinuousAction : ContinuousConstSMul Γ K where
  continuous_const_smul g := by
    change Continuous (fun x : K ↦ sl3DyadicCompletionMap g * x)
    exact continuous_const.mul continuous_id

/-- [The Haar probability of K collapses the orbit relation](goal) to the equivalence of pure states
of a separable unital C*-algebra [with an averaging](hyp:hD). -/
theorem sl3Dyadic_collapsingMeasure {D : Type u} [CStarAlgebra D] [SeparableSpace D]
    (hD : HasTraceAveraging D) [MeasurableSpace {f : WeakDual ℂ D // IsPureState f}]
    [BorelSpace {f : WeakDual ℂ D // IsPureState f}] :
    CollapsingMeasure (compactNormalizedHaar K) (fun x y ↦ y ∈ MulAction.orbit Γ x)
      (pureStateGNSEquivalent (A := D)) := by
  let _ : MetricSpace K := TopologicalSpace.metrizableSpaceMetric _
  have : PolishSpace K := inferInstance
  obtain ⟨_, _, hProb, _, hPreserving, hErgodic, hNull, _⟩ := sl3DyadicCompactAction
  let _ : IsProbabilityMeasure (compactNormalizedHaar K) := hProb
  let _ : ErgodicSMul Γ K (compactNormalizedHaar K) := hErgodic
  let _ : NullSingletonClass (compactNormalizedHaar K) := hNull
  have hMap : Measurable sl3DyadicCompletionMap := measurable_of_countable _
  have hAction : Measurable (fun z : Γ × K ↦ z.1 • z.2) := by
    change Measurable (fun z : Γ × K ↦ sl3DyadicCompletionMap z.1 * z.2)
    exact (hMap.comp measurable_fst).mul measurable_snd
  constructor
  · intro y
    have hCount : {z : K | y ∈ MulAction.orbit Γ z}.Countable := by
      have h1 : (MulAction.orbit Γ y).Countable := countable_range _
      exact h1.mono fun z hz ↦ MulAction.mem_orbit_symm.mp hz
    exact hCount.measure_zero _
  · intro S hS hpos f hf hom
    refine ae_orbitHom_of_positive_restriction (G := Γ) (μ := compactNormalizedHaar K)
      pureStateGNSEquivalent pureStateGNSEquivalent_equivalence
      (fun g ↦ (continuous_const_smul g).measurable) (fun F hF hOrbit ↦ ?_) hS hpos f hf
      fun x y h ↦ hom x y (MulAction.mem_orbit_iff.mpr h)
    obtain ⟨x₀, hx₀⟩ := ae_pureStateGNSEquivalent_of_averaging_orbit_hom
      (μ := compactNormalizedHaar K) hD F hF bhv2008_example_1_7_4_i_SL3Z hAction hPreserving hOrbit
    exact ⟨F x₀, hx₀⟩

local notation "B" => ReducedPointCrossedProduct Γ K

noncomputable local instance sl3DyadicCollapsePureMeasurableSpace :
    MeasurableSpace (WeakDual ℂ B) := borel _
local instance sl3DyadicCollapsePureBorelSpace : BorelSpace (WeakDual ℂ B) := ⟨rfl⟩

set_option maxHeartbeats 1800000 in
-- unfolding the crossed product and its action needs more time
/-- The point states give [a Borel embedding of K into the pure states of the crossed product B that
reduces the orbit relation to unitary equivalence](goal). -/
theorem sl3Dyadic_exists_pointState_embedding :
    ∃ i : K → {p : WeakDual ℂ B // IsPureState p}, MeasurableEmbedding i ∧
      ∀ x y, y ∈ MulAction.orbit Γ x ↔ pureStateGNSEquivalent (i x) (i y) := by
  classical
  obtain ⟨hFree, _, _, _, _, _, _, _⟩ := sl3DyadicCompactAction
  let i (x : K) : {p : WeakDual ℂ B // IsPureState p} :=
    reducedPointCrossedPureState x (fun g ↦ hFree g x)
  have hContinuous : Continuous i :=
    continuous_reducedPointCrossedPureState (fun x g ↦ hFree g x)
  have hInjective : Function.Injective i :=
    injective_reducedPointCrossedPureState (fun x g ↦ hFree g x)
  exact ⟨i, (hContinuous.isClosedEmbedding hInjective).measurableEmbedding, fun x y ↦
    (reducedPointCrossedPureState_gnsEquivalent_iff_orbit x y
      (fun g ↦ hFree g x) (fun g ↦ hFree g y)).symm⟩

set_option maxHeartbeats 1800000 in
-- unfolding the crossed product and its action needs more time
/-- **The collapsing measure of the crossed product.** [There is one probability on the pure states
of B that collapses their unitary equivalence to that of the pure states of every separable unital
C*-algebra with an averaging](goal). -/
theorem sl3Dyadic_exists_collapsingMeasure :
    ∃ ν : Measure {p : WeakDual ℂ B // IsPureState p}, IsProbabilityMeasure ν ∧
      ∀ (D : Type u) [CStarAlgebra D] [SeparableSpace D] [MeasurableSpace (WeakDual ℂ D)]
        [BorelSpace (WeakDual ℂ D)], HasTraceAveraging D →
        CollapsingMeasure ν (pureStateGNSEquivalent (A := B))
          (pureStateGNSEquivalent (A := D)) := by
  obtain ⟨i, hi, hOrbit⟩ := sl3Dyadic_exists_pointState_embedding
  obtain ⟨_, _, hProb, _⟩ := sl3DyadicCompactAction
  let _ : IsProbabilityMeasure (compactNormalizedHaar K) := hProb
  exact ⟨(compactNormalizedHaar K).map i,
    Measure.isProbabilityMeasure_map hi.measurable.aemeasurable, fun D _ _ _ _ hD ↦
      (sl3Dyadic_collapsingMeasure hD).map hi pureStateGNSEquivalent_equivalence hOrbit⟩

end Papers.DixmierSpectra260926319v2.Certificate
