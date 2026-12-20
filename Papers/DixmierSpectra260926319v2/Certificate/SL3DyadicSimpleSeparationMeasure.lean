module

public import Papers.DixmierSpectra260926319v2.Certificate.SL3DyadicCrossedPointStateMeasure
public import Papers.DixmierSpectra260926319v2.Certificate.SL3DyadicPositiveCARCollapse

/-!
# The measure and nonreduction in simple separation

The same point-state Haar pushforward has null GNS classes and forces
essential constancy into CAR on every positive Borel restriction.
The full-space case rules out a Borel reduction in that direction.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open MeasureTheory TopologicalSpace Set
open Toolkit.Tricks.Analysis.Normed

local notation "K" => SL3DyadicCompletion
local notation "Γ" => SL3Integer

local instance sl3DyadicSimpleSeparationMeasureCompletionMeasurableSpace : MeasurableSpace K := borel K
local instance sl3DyadicSimpleSeparationMeasureCompletionBorelSpace : BorelSpace K := ⟨rfl⟩

noncomputable local instance sl3DyadicSimpleSeparationMeasureAction : MulAction Γ K :=
  compactDenseTranslationAction sl3DyadicCompletionMap

local notation "B" => ReducedPointCrossedProduct Γ K
local notation "PureB" => {p : WeakDual ℂ B // IsPureState p}
local notation "PureCAR" => {p : WeakDual ℂ CARAlgebra // IsPureState p}

noncomputable local instance sl3DyadicSimpleSeparationMeasureCrossedProductMeasurableSpace : MeasurableSpace (WeakDual ℂ B) := borel _
local instance sl3DyadicSimpleSeparationMeasureCrossedProductBorelSpace : BorelSpace (WeakDual ℂ B) := ⟨rfl⟩

set_option maxHeartbeats 2400000 in
/-- The measure clauses of simple separation for the concrete algebras,
together with the impossibility of a Borel reduction into CAR. -/
theorem sl3Dyadic_simple_separation_measure
    [MeasurableSpace PureCAR] [BorelSpace PureCAR] :
    ∃ i : K → PureB, MeasurableEmbedding i ∧
      let ν := (compactNormalizedHaar K).map i
      IsProbabilityMeasure ν ∧
      (∀ p : PureB, ν {q | pureStateGNSEquivalent q p} = 0) ∧
      (∀ (f : PureB → PureCAR), Measurable f →
        (∀ p q, pureStateGNSEquivalent p q → pureStateGNSEquivalent (f p) (f q)) →
        ∃ p, ∀ᵐ q ∂ν, pureStateGNSEquivalent (f q) p) ∧
      (∀ (D : Set PureB), MeasurableSet D → 0 < ν D →
        ∀ (f : D → PureCAR), Measurable f →
          (∀ p q : D, pureStateGNSEquivalent (p : PureB) (q : PureB) →
            pureStateGNSEquivalent (f p) (f q)) →
          ∃ p, ∀ᵐ q : D ∂ν.comap (Subtype.val : D → PureB), pureStateGNSEquivalent (f q) p) ∧
      ¬ ∃ f : PureB → PureCAR, Measurable f ∧
        ∀ p q, pureStateGNSEquivalent (f p) (f q) ↔ pureStateGNSEquivalent p q := by
  obtain ⟨i, hi, hOrbit, hNull, hCollapse⟩ := sl3Dyadic_crossedPointState_measure
  let μ := compactNormalizedHaar K
  let ν := μ.map i
  letI : IsProbabilityMeasure μ := compactNormalizedHaar_isProbabilityMeasure
  letI : IsProbabilityMeasure ν := μ.isProbabilityMeasure_map hi.measurable.aemeasurable
  refine ⟨i, hi, inferInstanceAs (IsProbabilityMeasure ν), hNull, hCollapse, ?_, ?_⟩
  · intro D hD hPos f hf hHom
    exact sl3Dyadic_pushforward_car_collapse_on_positive_restriction
      i hi pureStateGNSEquivalent hOrbit hD hPos f hf hHom
  · rintro ⟨f, hf, hReduce⟩
    obtain ⟨p, hp⟩ := hCollapse f hf (fun x y => (hReduce x y).mpr)
    have hν : ν ≠ 0 := by
      intro h
      have hMass : ν univ = 1 := measure_univ
      rw [h, Measure.coe_zero, Pi.zero_apply] at hMass
      exact zero_ne_one hMass
    letI : (ae ν).NeBot := ae_neBot.mpr hν
    obtain ⟨x₀, hx₀⟩ := hp.exists
    have hConull : ∀ᵐ q ∂ν, q ∈ {q | pureStateGNSEquivalent q x₀} :=
      hp.mono fun q hq =>
        (hReduce q x₀).mp
          (pureStateGNSEquivalent_equivalence.trans hq
            (pureStateGNSEquivalent_equivalence.symm hx₀))
    have hNullClass : ∀ᵐ q ∂ν, q ∉ {q | pureStateGNSEquivalent q x₀} :=
      measure_eq_zero_iff_ae_notMem.mp (hNull x₀)
    obtain ⟨q, hq, hnq⟩ := (hConull.and hNullClass).exists
    exact hnq hq

end Papers.DixmierSpectra260926319v2.Certificate
