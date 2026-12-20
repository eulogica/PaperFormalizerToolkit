module

public import Mathlib.Dynamics.Ergodic.Action.OfMinimal
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.Metrizable.Basic

/-!
# Dense translations on a compact metrizable group

A dense injective group homomorphism gives a free minimal action by
left translations. Normalize Haar measure on the whole compact group.
The regular action is ergodic, and ergodicity descends to the dense
translation action. Infinitude rules out positive singleton mass.
-/

@[expose] public section

namespace Toolkit.Foundations.Topology

open Filter Function MeasureTheory Set TopologicalSpace

variable {Γ K : Type*} [Group Γ] [Group K]

/-- Left translation on the target, pulled back along a group homomorphism. -/
abbrev compactDenseTranslationAction (ι : Γ →* K) : MulAction Γ K :=
  MulAction.compHom K ι

/-- Injectivity of the homomorphism gives freeness by cancellation. -/
theorem compactDenseTranslation_free (ι : Γ →* K) (hInjective : Injective ι) :
    letI : MulAction Γ K := compactDenseTranslationAction ι
    ∀ (g : Γ) (x : K), g • x = x → g = 1 := by
  letI : MulAction Γ K := compactDenseTranslationAction ι
  intro g x hg
  change ι g * x = x at hg
  apply hInjective
  rw [map_one]
  exact mul_right_cancel (hg.trans (one_mul x).symm)

/-- Each orbit is a right translate of the dense range of the homomorphism. -/
theorem compactDenseTranslation_isMinimal [TopologicalSpace K] [ContinuousMul K]
    (ι : Γ →* K) (hDense : DenseRange ι) :
    letI : MulAction Γ K := compactDenseTranslationAction ι
    MulAction.IsMinimal Γ K := by
  letI : MulAction Γ K := compactDenseTranslationAction ι
  refine ⟨fun x => ?_⟩
  change DenseRange (fun g : Γ => ι g * x)
  exact (mul_right_surjective x).denseRange.comp hDense (continuous_mul_const x)

section Haar

variable [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MetrizableSpace K] [MeasurableSpace K] [BorelSpace K]

/-- Haar measure normalized to give mass one to the whole compact group. -/
noncomputable def compactNormalizedHaar (K : Type*) [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] : Measure K :=
  Measure.haarMeasure (⟨⟨Set.univ, isCompact_univ⟩, by simp⟩ : PositiveCompacts K)

theorem compactNormalizedHaar_isProbabilityMeasure :
    IsProbabilityMeasure (compactNormalizedHaar K) := by
  constructor
  exact Measure.haarMeasure_self

theorem compactNormalizedHaar_isHaarMeasure :
    (compactNormalizedHaar K).IsHaarMeasure := by
  unfold compactNormalizedHaar
  infer_instance

/-- A translation along the homomorphism is an ambient left translation. -/
theorem compactDenseTranslation_measurePreserving (ι : Γ →* K)
    (μ : Measure K) [μ.IsHaarMeasure] (g : Γ) :
    letI : MulAction Γ K := compactDenseTranslationAction ι
    MeasurePreserving (fun x : K => g • x) μ μ := by
  letI : MulAction Γ K := compactDenseTranslationAction ι
  change MeasurePreserving (fun x : K => ι g * x) μ μ
  exact measurePreserving_mul_left μ (ι g)

/-- Restrict ergodicity of the regular Haar action to the dense translations. -/
theorem compactDenseTranslation_ergodicSMul (ι : Γ →* K) (hDense : DenseRange ι)
    (μ : Measure K) [IsProbabilityMeasure μ] [μ.IsHaarMeasure] :
    letI : MulAction Γ K := compactDenseTranslationAction ι
    ErgodicSMul Γ K μ := by
  letI : MulAction Γ K := compactDenseTranslationAction ι
  letI : SecondCountableTopology K := inferInstance
  letI : μ.InnerRegular := inferInstance
  letI : MulAction.IsMinimal Γ K := compactDenseTranslation_isMinimal ι hDense
  letI : IsScalarTower Γ K K := SMul.comp.isScalarTower (ι : Γ → K)
  letI : ErgodicSMul K K μ := inferInstance
  exact ErgodicSMul.trans_isMinimal (M := Γ) μ K

/-- A positive common mass of the singletons would make the total mass infinite. -/
theorem compactDenseTranslation_nullSingletonClass [Infinite K]
    (μ : Measure K) [IsFiniteMeasure μ] [μ.IsHaarMeasure] : NullSingletonClass μ := by
  have hOne : μ ({1} : Set K) = 0 := by
    by_contra hNonzero
    have hTop : μ (Set.univ : Set K) = ⊤ :=
      (Set.infinite_univ : (Set.univ : Set K).Infinite).meas_eq_top
        ⟨μ ({1} : Set K), hNonzero, fun x _ => (Measure.haar_singleton μ x).ge⟩
    exact measure_ne_top μ Set.univ hTop
  exact ⟨fun x => (Measure.haar_singleton μ x).trans hOne⟩

/-- The action conclusions for the normalized Haar measure on the compact group. -/
theorem compactDenseTranslation_facts [Infinite K]
    (ι : Γ →* K) (hInjective : Injective ι) (hDense : DenseRange ι) :
    letI : MulAction Γ K := compactDenseTranslationAction ι
    let μ := compactNormalizedHaar K
    (∀ (g : Γ) (x : K), g • x = x → g = 1) ∧
      MulAction.IsMinimal Γ K ∧ IsProbabilityMeasure μ ∧ μ.IsHaarMeasure ∧
      (∀ g : Γ, MeasurePreserving (fun x : K => g • x) μ μ) ∧
      ErgodicSMul Γ K μ ∧ NullSingletonClass μ := by
  letI : MulAction Γ K := compactDenseTranslationAction ι
  let μ := compactNormalizedHaar K
  letI : IsProbabilityMeasure μ := compactNormalizedHaar_isProbabilityMeasure
  letI : μ.IsHaarMeasure := compactNormalizedHaar_isHaarMeasure
  exact ⟨compactDenseTranslation_free ι hInjective, compactDenseTranslation_isMinimal ι hDense,
    inferInstance, inferInstance, compactDenseTranslation_measurePreserving ι μ,
    compactDenseTranslation_ergodicSMul ι hDense μ, compactDenseTranslation_nullSingletonClass μ⟩

end Haar

end Toolkit.Foundations.Topology
