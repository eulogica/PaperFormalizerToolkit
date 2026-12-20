module

public import Papers.DixmierSpectra260926319v2.Certificate.FarahCARLowerBound
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseErgodicTraceState
public import Papers.DixmierSpectra260926319v2.Certificate.SL3DyadicSimpleSeparationMeasure
public import Mathlib.MeasureTheory.MeasurableSpace.Instances

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open MeasureTheory TopologicalSpace Set
open Toolkit.Tricks.Analysis.Normed

local notation "K" => SL3DyadicCompletion
local notation "Γ" => SL3Integer

local instance sl3DyadicStrictPureComparisonCompletionMeasurableSpace : MeasurableSpace K := borel K
local instance sl3DyadicStrictPureComparisonCompletionBorelSpace : BorelSpace K := ⟨rfl⟩

noncomputable local instance sl3DyadicStrictPureComparisonAction : MulAction Γ K :=
  compactDenseTranslationAction sl3DyadicCompletionMap

local notation "B" => ReducedPointCrossedProduct Γ K
local notation "PureB" => {p : WeakDual ℂ B // IsPureState p}
local notation "PureCAR" => {p : WeakDual ℂ CARAlgebra // IsPureState p}

noncomputable local instance sl3DyadicStrictPureComparisonCrossedProductMeasurableSpace : MeasurableSpace (WeakDual ℂ B) := borel _
local instance sl3DyadicStrictPureComparisonCrossedProductBorelSpace : BorelSpace (WeakDual ℂ B) := ⟨rfl⟩

variable [MeasurableSpace (WeakDual ℂ CARAlgebra)] [BorelSpace (WeakDual ℂ CARAlgebra)]

/-- A Borel classifier would have all its coordinates essentially constant on
the point-state image of the ergodic action. This contradicts nullity of each class. -/
theorem sl3Dyadic_crossed_pureState_nonsmooth :
    ¬ BorelReduces (pureStateGNSEquivalent (A := B)) (fun x y : ℕ → Bool => x = y) := by
  classical
  rintro ⟨f, hf, hClassify⟩
  letI : MeasurableSpace (WeakDual ℂ CARAlgebra) := borel _
  letI : BorelSpace (WeakDual ℂ CARAlgebra) := ⟨rfl⟩
  obtain ⟨i, hi, hOrbit, hNull, _⟩ :=
    sl3Dyadic_crossedPointState_measure
  let μ := compactNormalizedHaar K
  obtain ⟨_, _, hProb, _, _, hErg, _, _⟩ := sl3DyadicCompactAction
  letI : IsProbabilityMeasure μ := hProb
  letI : ErgodicSMul Γ K μ := hErg
  have hInv (g : Γ) (x : K) : f (i (g • x)) = f (i x) := by
    symm
    exact (hClassify (i x) (i (g • x))).mp
      ((hOrbit x (g • x)).mpr (MulAction.mem_orbit_iff.mpr ⟨g, rfl⟩))
  have hCoordinate (n : ℕ) : ∃ b : Bool, ∀ᵐ x ∂μ, f (i x) n = b := by
    exact ae_eq_const_of_ergodic_smul_invariant (G := Γ) (fun x : K => f (i x) n)
      ((measurable_pi_apply n).comp (hf.comp hi.measurable))
      (fun g => Filter.Eventually.of_forall fun x => congrFun (hInv g x) n)
  let b (n : ℕ) : Bool := Classical.choose (hCoordinate n)
  have hb (n : ℕ) : ∀ᵐ x ∂μ, f (i x) n = b n :=
    Classical.choose_spec (hCoordinate n)
  have hAE : ∀ᵐ x ∂μ, f (i x) = b :=
    (ae_all_iff.mpr hb).mono fun _ hx => funext hx
  have hμ : μ ≠ 0 := by
    intro h
    have hMass : μ univ = 1 := measure_univ
    rw [h, Measure.coe_zero, Pi.zero_apply] at hMass
    exact zero_ne_one hMass
  letI : (ae μ).NeBot := ae_neBot.mpr hμ
  obtain ⟨x₀, hx₀⟩ := hAE.exists
  let Q (q : PureB) : Prop := pureStateGNSEquivalent q (i x₀)
  have hOnK : ∀ᵐ x ∂μ, Q (i x) :=
    hAE.mono fun x hx => (hClassify (i x) (i x₀)).mpr (hx.trans hx₀.symm)
  have hOutside : ∀ᵐ x ∂μ, ¬ Q (i x) := by
    have hNullClass : ∀ᵐ q ∂μ.map i, ¬ Q q :=
      measure_eq_zero_iff_ae_notMem.mp (hNull (i x₀))
    exact (hi.ae_map_iff (μ := μ) (p := fun q => ¬ Q q)).mp hNullClass
  obtain ⟨x, hx, hnx⟩ := (hOnK.and hOutside).exists
  exact hnx hx

/-- Strict Borel reducibility of the concrete CAR pure-state relation to that
of the dyadic reduced crossed product. -/
theorem sl3Dyadic_strict_pureState_comparison [SeparableSpace B] :
    StrictBorelReduces (pureStateGNSEquivalent (A := CARAlgebra))
      (pureStateGNSEquivalent (A := B)) := by
  refine ⟨farah2011_proposition_3_car_reduction_of_nonsmooth
    sl3Dyadic_crossed_pureState_nonsmooth, ?_⟩
  rintro ⟨f, hf, hReduce⟩
  obtain ⟨_, _, _, _, _, _, hNoReduce⟩ := sl3Dyadic_simple_separation_measure
  exact hNoReduce ⟨f, hf, fun p q => (hReduce p q).symm⟩

end Papers.DixmierSpectra260926319v2.Certificate
