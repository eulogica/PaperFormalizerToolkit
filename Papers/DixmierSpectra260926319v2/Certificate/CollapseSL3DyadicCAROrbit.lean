module

public import Papers.DixmierSpectra260926319v2.Certificate.CollapseCARPureStateOrbit
public import Papers.DixmierSpectra260926319v2.Certificate.SL3DyadicCompactAction

/-!
# CAR collapse for the dyadic compact action

Apply the pure-state collapse theorem to the actual dyadic completion
of SL₃(ℤ), with its normalized Haar probability measure.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open MeasureTheory TopologicalSpace
open Toolkit.Tricks.Analysis.Normed

local instance : MeasurableSpace SL3DyadicCompletion := borel SL3DyadicCompletion
local instance : BorelSpace SL3DyadicCompletion := ⟨rfl⟩
local instance : MeasurableSpace SL3Integer := ⊤
local instance : DiscreteMeasurableSpace SL3Integer := ⟨fun _ => by trivial⟩
local instance : Countable SL3Integer := by
  change Countable {M : Matrix (Fin 3) (Fin 3) ℤ // M.det = 1}
  letI : Countable (Matrix (Fin 3) (Fin 3) ℤ) :=
    inferInstanceAs (Countable (Fin 3 → Fin 3 → ℤ))
  infer_instance

noncomputable local instance : MulAction SL3Integer SL3DyadicCompletion :=
  compactDenseTranslationAction sl3DyadicCompletionMap

local notation "PureCAR" => {p : WeakDual ℂ CARAlgebra // IsPureState p}

/-- A Borel pure-state homomorphism on the dyadic compact action is
Haar-almost everywhere constant up to GNS equivalence. -/
theorem ae_pureStateGNSEquivalent_of_sl3Dyadic_orbit_hom
    [MeasurableSpace PureCAR] [BorelSpace PureCAR]
    (F : SL3DyadicCompletion → PureCAR) (hF : Measurable F)
    (hOrbit : ∀ (g : SL3Integer) (x : SL3DyadicCompletion),
      pureStateGNSEquivalent (F x) (F (g • x))) :
    ∃ x₀, ∀ᵐ x ∂compactNormalizedHaar SL3DyadicCompletion, pureStateGNSEquivalent (F x) (F x₀) := by
  letI : MetricSpace SL3DyadicCompletion := TopologicalSpace.metrizableSpaceMetric _
  haveI : PolishSpace SL3DyadicCompletion := inferInstance
  obtain ⟨_, _, hProb, _, hPreserving, hErgodic, _, hT⟩ := sl3DyadicCompactAction
  letI : IsProbabilityMeasure (compactNormalizedHaar SL3DyadicCompletion) := hProb
  letI : ErgodicSMul SL3Integer SL3DyadicCompletion (compactNormalizedHaar SL3DyadicCompletion) :=
    hErgodic
  have hMap : Measurable sl3DyadicCompletionMap := measurable_of_countable _
  have hAction : Measurable (fun z : SL3Integer × SL3DyadicCompletion => z.1 • z.2) := by
    change Measurable (fun z : SL3Integer × SL3DyadicCompletion =>
      sl3DyadicCompletionMap z.1 * z.2)
    exact (hMap.comp measurable_fst).mul measurable_snd
  exact ae_pureStateGNSEquivalent_of_car_orbit_hom
    (μ := compactNormalizedHaar SL3DyadicCompletion)
    (denseSeq CARAlgebra) (denseRange_denseSeq CARAlgebra) F hF hT hAction hPreserving hOrbit

end Papers.DixmierSpectra260926319v2.Certificate
