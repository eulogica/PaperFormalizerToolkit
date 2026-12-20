module

public import Toolkit.Staging.PedersenFellMooreRanksAThmRobertson.CoefficientStateCorrespondence
public import Toolkit.Staging.PedersenFellMooreRanksAThmRobertson.PureStateDetection
public import Toolkit.Staging.PedersenFellMooreRanksAThmRobertson.CyclicUnitaryRealization

/-! Private integration linearity and pure-state extremality transfer. -/

@[expose] public section

universe u

open MeasureTheory
open Toolkit.Tricks.Topology

namespace Papers.PedersenFellMooreRanks

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

omit [T2Space G] in
theorem coefficientRepresentative_integrable_of_bound
    (f : HaarL1 G) (hf : HaarL1Representative G f)
    (φ : G → ℂ) (hc : Continuous φ) (C : ℝ) (hC : ∀ x, ‖φ x‖ ≤ C) :
    Integrable (fun x ↦ hf.toFun x * φ x) (Measure.haar (G := G)) := by
  have hfi : Integrable (fun x ↦ f x) (Measure.haar (G := G)) :=
    memLp_one_iff_integrable.mp (Lp.memLp f)
  have hhi : Integrable hf.toFun (Measure.haar (G := G)) := hfi.congr hf.ae_eq.symm
  exact hhi.mul_bdd hc.aestronglyMeasurable (Filter.Eventually.of_forall hC)

theorem RepresentsContinuousCoefficient.smul
    {F : WeakDual ℂ (FullGroupCStarAlgebra G)} {φ : G → ℂ}
    (hF : RepresentsContinuousCoefficient G F φ) (r : ℝ) :
    RepresentsContinuousCoefficient G (r • F) (r • φ) := by
  intro f hf
  change r • F (haarL1CStarMap G f) = ∫ x, hf.toFun x * (r • φ x) ∂Measure.haar (G := G)
  rw [hF f hf]
  simp_rw [mul_smul_comm]
  rw [integral_smul]

theorem RepresentsContinuousCoefficient.linearCombination
    {F K : WeakDual ℂ (FullGroupCStarAlgebra G)} {φ ψ : G → ℂ}
    (hF : RepresentsContinuousCoefficient G F φ)
    (hK : RepresentsContinuousCoefficient G K ψ)
    (hφ : Continuous φ) (hψ : Continuous ψ)
    (C D : ℝ) (hC : ∀ x, ‖φ x‖ ≤ C) (hD : ∀ x, ‖ψ x‖ ≤ D) (r s : ℝ) :
    RepresentsContinuousCoefficient G (r • F + s • K) (r • φ + s • ψ) := by
  intro f hf
  change r • F (haarL1CStarMap G f) + s • K (haarL1CStarMap G f) =
    ∫ x, hf.toFun x * (r • φ x + s • ψ x) ∂Measure.haar (G := G)
  rw [hF f hf, hK f hf]
  simp_rw [mul_add, mul_smul_comm]
  have hir : Integrable (fun x ↦ r • (hf.toFun x * φ x)) (Measure.haar (G := G)) :=
    (coefficientRepresentative_integrable_of_bound G f hf φ hφ C hC).smul r
  have his : Integrable (fun x ↦ s • (hf.toFun x * ψ x)) (Measure.haar (G := G)) :=
    (coefficientRepresentative_integrable_of_bound G f hf ψ hψ D hD).smul s
  rw [integral_add hir his, integral_smul, integral_smul]

theorem exists_state_represents_positiveDefinite
    (φ : G → ℂ) (hφ : φ ∈ normalizedContinuousPositiveDefiniteFunctions G) :
    ∃ F : WeakDual ℂ (FullGroupCStarAlgebra G),
      F ∈ Toolkit.Tricks.Analysis.Normed.quasiStateSpace (FullGroupCStarAlgebra G) ∧
      RepresentsContinuousCoefficient G F φ := by
  obtain ⟨E, hNorm, hInner, hComplete, ρ, ξ, hξ, hUnitary, hcoeff, _⟩ :=
    exists_cyclic_unitary_of_normalized_positiveDefinite φ hφ
  let π := unitaryActionToPaper ρ hUnitary.1 hUnitary.2
  obtain ⟨F, hF, hFrep⟩ := exists_state_represents_unit_coefficient G π ξ hξ
  refine ⟨F, hF, ?_⟩
  have hφeq : φ = (fun g ↦ inner ℂ ξ (π.op g ξ)) := funext hcoeff
  rw [hφeq]
  exact hFrep

theorem extreme_coefficient_of_scaled_pure_state
    (F : WeakDual ℂ (FullGroupCStarAlgebra G))
    (hPure : Toolkit.Tricks.Analysis.Normed.IsPureState F)
    (ψ : G → ℂ) (hψ : ψ ∈ normalizedContinuousPositiveDefiniteFunctions G)
    (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1)
    (hRepF : RepresentsContinuousCoefficient G F (r • ψ)) :
    ψ ∈ Set.extremePoints ℝ (normalizedContinuousPositiveDefiniteFunctions G) := by
  refine ⟨hψ, ?_⟩
  intro ψ₁ hψ₁ ψ₂ hψ₂ hsegment
  obtain ⟨a, b, ha, hb, hab, hsplit⟩ := hsegment
  obtain ⟨F₁, hF₁, hRep₁⟩ := exists_state_represents_positiveDefinite G ψ₁ hψ₁
  obtain ⟨F₂, hF₂, hRep₂⟩ := exists_state_represents_positiveDefinite G ψ₂ hψ₂
  have hRepCombo := hRep₁.linearCombination G hRep₂ hψ₁.1 hψ₂.1 1 1
    (norm_le_one_of_normalized_positiveDefinite ψ₁ hψ₁)
    (norm_le_one_of_normalized_positiveDefinite ψ₂ hψ₂) (a * r) (b * r)
  have hcoefficient : (a * r) • ψ₁ + (b * r) • ψ₂ = r • ψ := by
    rw [← hsplit, smul_add, smul_smul, smul_smul]
    simp only [mul_comm]
  rw [hcoefficient] at hRepCombo
  have hcomb : a • (r • F₁) + b • (r • F₂) = F := by
    apply weakDual_eq_of_haarL1CStarMap_eq G
    intro f
    change a • (r • F₁ (haarL1CStarMap G f)) +
      b • (r • F₂ (haarL1CStarMap G f)) = F (haarL1CStarMap G f)
    rw [smul_smul, smul_smul]
    exact (hRepCombo f (haarL1CanonicalRepresentative G f)).trans
      (hRepF f (haarL1CanonicalRepresentative G f)).symm
  have hscale₁ : r • F₁ ∈ Toolkit.Tricks.Analysis.Normed.quasiStateSpace
      (FullGroupCStarAlgebra G) :=
    Toolkit.Tricks.Analysis.Normed.smul_mem_quasiStateSpace_of_nonneg_le_one
      F₁ hF₁ r hr.le hr1
  have hscale₂ : r • F₂ ∈ Toolkit.Tricks.Analysis.Normed.quasiStateSpace
      (FullGroupCStarAlgebra G) :=
    Toolkit.Tricks.Analysis.Normed.smul_mem_quasiStateSpace_of_nonneg_le_one
      F₂ hF₂ r hr.le hr1
  have hfirst : r • F₁ = F := hPure.2.2 hscale₁ hscale₂ ⟨a, b, ha, hb, hab, hcomb⟩
  have hRepFirst := hRep₁.smul G r
  rw [hfirst] at hRepFirst
  have heq : r • ψ₁ = r • ψ := coefficient_eq_of_representsContinuousCoefficient G F
    _ _ (hψ₁.1.const_smul r) (hψ.1.const_smul r) hRepFirst hRepF
  exact (smul_right_injective (G → ℂ) hr.ne') heq


end Papers.PedersenFellMooreRanks
