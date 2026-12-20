module

public import Papers.DixmierSpectra260926319v2.Certificate.CompactDenseTranslation
public import Papers.DixmierSpectra260926319v2.Certificate.PublishedSL3PropertyT

/-!
# The Property (T) action in the compact translation example

The action is the canonical left translation along a group homomorphism.
The actual dyadic completion supplies the dense homomorphism.
-/

@[expose] public section

universe u

namespace Papers.DixmierSpectra260926319v2.Certificate

open MeasureTheory TopologicalSpace

/-- The compact translation action of SL₃(ℤ) is Haar-ergodic, and the
acting discrete group has the Property (T) used in the collapse theorem. -/
theorem compactSL3DenseTranslation_ergodic_propertyT
    {K : Type u} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MetrizableSpace K] [MeasurableSpace K] [BorelSpace K]
    (ι : Matrix.SpecialLinearGroup (Fin 3) ℤ →* K) (hDense : DenseRange ι) :
    letI : MulAction (Matrix.SpecialLinearGroup (Fin 3) ℤ) K :=
      compactDenseTranslationAction ι
    ErgodicSMul (Matrix.SpecialLinearGroup (Fin 3) ℤ) K (compactNormalizedHaar K) ∧
      DiscretePropertyT.{0, u} (Matrix.SpecialLinearGroup (Fin 3) ℤ) := by
  letI : MulAction (Matrix.SpecialLinearGroup (Fin 3) ℤ) K :=
    compactDenseTranslationAction ι
  letI : IsProbabilityMeasure (compactNormalizedHaar K) :=
    compactNormalizedHaar_isProbabilityMeasure
  letI : (compactNormalizedHaar K).IsHaarMeasure :=
    compactNormalizedHaar_isHaarMeasure
  exact ⟨compactDenseTranslation_ergodicSMul ι hDense (compactNormalizedHaar K),
    bhv2008_example_1_7_4_i_SL3Z⟩

end Papers.DixmierSpectra260926319v2.Certificate
