module

public import Toolkit.Staging.PedersenFellMooreRanksAThmRobertson.CoefficientStateCorrespondence
public import Toolkit.Staging.PedersenFellMooreRanksAThmRobertson.PureStateDetection
public import Toolkit.Staging.PedersenFellMooreRanksAThmRobertson.CyclicUnitaryRealization

/-! Private construction of an actual translated C*-algebra element and a detecting pure state. -/

@[expose] public section

universe u

open MeasureTheory
open Toolkit.Tricks.Topology

namespace Papers.PedersenFellMooreRanks

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

theorem exists_pure_state_detecting_translate
    (φ : G → ℂ) (hφ : φ ∈ normalizedContinuousPositiveDefiniteFunctions G)
    (g : G) (hDetect : φ g ≠ 1) :
    ∃ (f : HaarL1 G) (F : WeakDual ℂ (FullGroupCStarAlgebra G)),
      Toolkit.Tricks.Analysis.Normed.IsPureState F ∧
      F (haarL1CStarMap G (haarL1LeftTranslate G g f) - haarL1CStarMap G f) ≠ 0 := by
  obtain ⟨E, hNorm, hInner, hComplete, ρ, ξ, hξ, hUnitary, hcoeff, _⟩ :=
    exists_cyclic_unitary_of_normalized_positiveDefinite φ hφ
  let π := unitaryActionToPaper ρ hUnitary.1 hUnitary.2
  have hcoef (x : G) : inner ℂ ξ (π.op x ξ) = φ x := (hcoeff x).symm
  let d : G → ℂ := fun x ↦ φ (g * x) - φ x
  have hd : Continuous d := (hφ.1.comp (continuous_const.mul continuous_id)).sub hφ.1
  have hd1 : d 1 ≠ 0 := by simpa [d, hφ.2.1] using sub_ne_zero.mpr hDetect
  obtain ⟨h, hc, hcompact, hi, hTest⟩ :=
    exists_integrable_test_detecting_continuous (Measure.haar (G := G)) d hd 1 hd1
  let f : HaarL1 G := (memLp_one_iff_integrable.mpr hi).toLp h
  let hf : HaarL1Representative G f := integrableHaarL1Representative G h hi
  obtain ⟨F₀, hF₀, hF₀eval⟩ := exists_integrated_vectorQuasiState G π ξ (by
    rw [hξ]
    norm_num)
  let b := haarL1CStarMap G (haarL1LeftTranslate G g f) - haarL1CStarMap G f
  have hj (k : HaarL1 G) : integratedForm G π (haarL1CStarMap G k) =
      integratedL1Form G π k := integratedForm_agrees G π k
  have hFirst : inner ℂ ξ (π.op g (integratedL1Form G π f ξ)) =
      ∫ x, h x * φ (g * x) ∂Measure.haar (G := G) := by
    rw [← (π.op g).adjoint_inner_left,
      integratedL1Form_coefficient G π f hf ξ ((π.op g).adjoint ξ)]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x ↦ by
      dsimp only [hf, integrableHaarL1Representative]
      rw [(π.op g).adjoint_inner_left, ← mul_apply_eq_comp, ← π.map_mul, hcoef]
  have hSecond : inner ℂ ξ (integratedL1Form G π f ξ) =
      ∫ x, h x * φ x ∂Measure.haar (G := G) := by
    rw [integratedL1Form_coefficient G π f hf ξ ξ]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x ↦ by
      dsimp only [hf, integrableHaarL1Representative]
      rw [hcoef]
  have hiFirst : Integrable (fun x ↦ h x * φ (g * x)) (Measure.haar (G := G)) :=
    (hc.mul (hφ.1.comp (continuous_const.mul continuous_id))).integrable_of_hasCompactSupport
      hcompact.mul_right
  have hiSecond : Integrable (fun x ↦ h x * φ x) (Measure.haar (G := G)) :=
    (hc.mul hφ.1).integrable_of_hasCompactSupport hcompact.mul_right
  have hF₀b : F₀ b ≠ 0 := by
    have heval : F₀ b = ∫ x, h x * d x ∂Measure.haar (G := G) := by
      dsimp only [b]
      rw [hF₀eval, map_sub, sub_apply, inner_sub_right,
        hj, hj, integratedL1Form_leftTranslate, mul_apply_eq_comp, hFirst, hSecond,
        ← integral_sub hiFirst hiSecond]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x ↦ by dsimp only [d]; ring
    rw [heval]
    exact hTest
  obtain ⟨F, hPure, hFb⟩ :=
    Toolkit.Tricks.Analysis.Normed.exists_isPureState_detecting b F₀ hF₀ hF₀b
  exact ⟨f, F, hPure, hFb⟩


end Papers.PedersenFellMooreRanks
