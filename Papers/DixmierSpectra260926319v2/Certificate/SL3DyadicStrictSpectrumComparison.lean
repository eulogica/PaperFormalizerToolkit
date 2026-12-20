module

public import Papers.DixmierSpectra260926319v2.Certificate.BorelGNSQuotient
public import Papers.DixmierSpectra260926319v2.Certificate.ReducedPointCrossedSeparability
public import Papers.DixmierSpectra260926319v2.Certificate.ReducedPointCrossedSimplicity
public import Papers.DixmierSpectra260926319v2.Certificate.SL3DyadicStrictPureComparison

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open TopologicalSpace
open Toolkit.Tricks.Analysis.Normed

local notation "K" => SL3DyadicCompletion
local notation "Γ" => SL3Integer

local instance sl3DyadicStrictSpectrumComparisonCompletionMeasurableSpace : MeasurableSpace K := borel K
local instance sl3DyadicStrictSpectrumComparisonCompletionBorelSpace : BorelSpace K := ⟨rfl⟩

local instance sl3DyadicStrictSpectrumComparisonFactorTopology (n : ℕ) : TopologicalSpace (SL3DyadicFactor n) := ⊥

local instance sl3DyadicStrictSpectrumComparisonGroupCountable : Countable Γ := by
  change Countable {M : Matrix (Fin 3) (Fin 3) ℤ // M.det = 1}
  letI : Countable (Matrix (Fin 3) (Fin 3) ℤ) :=
    inferInstanceAs (Countable (Fin 3 → Fin 3 → ℤ))
  infer_instance

noncomputable local instance sl3DyadicStrictSpectrumComparisonAction : MulAction Γ K :=
  compactDenseTranslationAction sl3DyadicCompletionMap

local instance sl3DyadicStrictSpectrumComparisonContinuousAction : ContinuousConstSMul Γ K where
  continuous_const_smul g := by
    change Continuous (fun x : K => sl3DyadicCompletionMap g * x)
    exact continuous_const.mul continuous_id

local notation "B" => ReducedPointCrossedProduct Γ K

noncomputable local instance sl3DyadicStrictSpectrumComparisonCrossedProductMeasurableSpace : MeasurableSpace (WeakDual ℂ B) := borel _
local instance sl3DyadicStrictSpectrumComparisonCrossedProductBorelSpace : BorelSpace (WeakDual ℂ B) := ⟨rfl⟩

noncomputable local instance sl3DyadicStrictSpectrumComparisonCARMeasurableSpace : MeasurableSpace (WeakDual ℂ CARAlgebra) := borel _
local instance sl3DyadicStrictSpectrumComparisonCARBorelSpace : BorelSpace (WeakDual ℂ CARAlgebra) := ⟨rfl⟩

/-- The concrete dyadic reduced crossed product is separable. -/
theorem sl3Dyadic_crossedProduct_separableSpace : SeparableSpace B := by
  letI : ∀ n : ℕ, SecondCountableTopology (SL3DyadicFactor n) :=
    fun n => @Finite.toSecondCountableTopology (SL3DyadicFactor n) _ (finite_sl3DyadicFactor n)
  letI : SecondCountableTopology (∀ n : ℕ, SL3DyadicFactor n) := inferInstance
  letI : SecondCountableTopology K :=
    Subtype.secondCountableTopology (sl3DyadicProductClosure : Set (∀ n, SL3DyadicFactor n))
  exact reducedPointCrossedProduct_separableSpace

/-- The named simplicity result applies to the concrete free minimal action. -/
theorem sl3Dyadic_crossedProduct_simple : IsTopologicallySimpleCStarAlgebra B := by
  obtain ⟨hFree, hMinimal, _, _, _, _, _, _⟩ := sl3DyadicCompactAction
  exact archboldSpielberg1994_corollary_theorem_1_simple_reducedPointCrossedProduct
    hMinimal hFree

/-- The strict comparison on the fixed-Hilbert-model irreducible representation
codes of CAR and the concrete dyadic reduced crossed product. The forward
and reverse transports use the measurable GNS and first-vector maps. -/
theorem sl3Dyadic_strict_spectrum_comparison
    (a : ℕ → CARAlgebra) (ha : DenseRange a) (haOne : a 0 = 1)
    (b : ℕ → B) (hb : DenseRange b) :
    StrictBorelReduces (GNSCodeUnitaryEquivalent (A := CARAlgebra))
      (GNSCodeUnitaryEquivalent (A := B)) := by
  letI : SeparableSpace B := sl3Dyadic_crossedProduct_separableSpace
  have hStrict := sl3Dyadic_strict_pureState_comparison
  have hCodesToCAR : BorelReduces (GNSCodeUnitaryEquivalent (A := CARAlgebra))
      (pureStateGNSEquivalent (A := CARAlgebra)) :=
    ⟨gnsCodeFirstVectorPureState, measurable_gnsCodeFirstVectorPureState,
      gnsCodeUnitaryEquivalent_iff_firstVector a ha haOne⟩
  have hCrossToCodes : BorelReduces (pureStateGNSEquivalent (A := B))
      (GNSCodeUnitaryEquivalent (A := B)) :=
    ⟨pureStateGNSCodeMap b hb, measurable_pureStateGNSCodeMap b hb,
      pureStateGNSEquivalent_iff_codeUnitaryEquivalent b hb⟩
  refine ⟨hCodesToCAR.trans (hStrict.1.trans hCrossToCodes), ?_⟩
  intro h
  exact hStrict.2 (hCrossToCodes.trans (h.trans hCodesToCAR))

/-- Strict comparison on the concrete spectra with the dense inputs chosen
from separability. -/
theorem sl3Dyadic_strict_spectrum :
    StrictBorelReduces (GNSCodeUnitaryEquivalent (A := CARAlgebra))
      (GNSCodeUnitaryEquivalent (A := B)) := by
  letI : SeparableSpace B := sl3Dyadic_crossedProduct_separableSpace
  let a : ℕ → CARAlgebra
    | 0 => 1
    | n + 1 => denseSeq CARAlgebra n
  have ha : DenseRange a := by
    have hDense : Dense (Set.range (denseSeq CARAlgebra)) := denseRange_denseSeq _
    apply hDense.mono
    rintro _ ⟨n, rfl⟩
    exact ⟨n + 1, rfl⟩
  exact sl3Dyadic_strict_spectrum_comparison a ha rfl (denseSeq B) (denseRange_denseSeq B)

end Papers.DixmierSpectra260926319v2.Certificate
