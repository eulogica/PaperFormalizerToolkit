module

public import Toolkit.Staging.PedersenFellMooreRanksAThmRobertson.HaarTestSeparation
public import Toolkit.Staging.PedersenFellMooreRanksAThmRobertson.IntegratedLeftTranslation
public import Toolkit.Staging.PedersenFellMooreRanksAThmRobertson.CStarCoefficientAdapters
public import Toolkit.Staging.PedersenFellMooreRanksAThmRobertson.PositiveDefiniteGeometry

/-! Private coefficient/state correspondence using actual Haar L1 tests. -/

@[expose] public section

universe u

open MeasureTheory

namespace Papers.PedersenFellMooreRanks

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

noncomputable def haarL1CStarMap : HaarL1 G →ₗ[ℂ] FullGroupCStarAlgebra G :=
  (fullGroupCStarCompletionMap G).comp
    (Submodule.mkQ (fullGroupCStarConstruction G).completion.nullSubmodule)

theorem haarL1CStarMap_denseRange : DenseRange (haarL1CStarMap G) := by
  let N := (fullGroupCStarConstruction G).completion.nullSubmodule
  have hrange : Set.range (haarL1CStarMap G) = Set.range (fullGroupCStarCompletionMap G) := by
    ext x
    constructor
    · rintro ⟨f, rfl⟩
      exact ⟨Submodule.mkQ N f, rfl⟩
    · rintro ⟨q, rfl⟩
      obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective N q
      exact ⟨f, rfl⟩
  change Dense (Set.range (haarL1CStarMap G))
  rw [hrange]
  exact (fullGroupCStarConstruction G).completion.dense_range

def RepresentsContinuousCoefficient
    (F : WeakDual ℂ (FullGroupCStarAlgebra G)) (φ : G → ℂ) : Prop :=
  ∀ (f : HaarL1 G) (hf : HaarL1Representative G f),
    F (haarL1CStarMap G f) = ∫ x, hf.toFun x * φ x ∂Measure.haar (G := G)

theorem weakDual_eq_of_haarL1CStarMap_eq
    (F K : WeakDual ℂ (FullGroupCStarAlgebra G))
    (h : ∀ f : HaarL1 G, F (haarL1CStarMap G f) = K (haarL1CStarMap G f)) : F = K := by
  have heq : (fun a ↦ F a) = (fun a ↦ K a) := (haarL1CStarMap_denseRange G).equalizer
    F.toStrongDual.continuous K.toStrongDual.continuous (funext h)
  exact DFunLike.ext _ _ (congrFun heq)

noncomputable def integrableHaarL1Representative (h : G → ℂ)
    (hi : Integrable h (Measure.haar (G := G))) :
    HaarL1Representative G ((memLp_one_iff_integrable.mpr hi).toLp h) where
  toFun := h
  ae_eq := (memLp_one_iff_integrable.mpr hi).coeFn_toLp.symm
  aestronglyMeasurable := hi.aestronglyMeasurable

theorem coefficient_eq_of_representsContinuousCoefficient
    (F : WeakDual ℂ (FullGroupCStarAlgebra G)) (φ ψ : G → ℂ)
    (hφ : Continuous φ) (hψ : Continuous ψ)
    (hFφ : RepresentsContinuousCoefficient G F φ)
    (hFψ : RepresentsContinuousCoefficient G F ψ) : φ = ψ := by
  have hzero : (fun x ↦ φ x - ψ x) = 0 :=
    Toolkit.Tricks.Topology.continuous_eq_zero_of_integrable_tests
      (Measure.haar (G := G)) _ (hφ.sub hψ) (by
        intro h hc hcompact hi
        have hiφ : Integrable (fun x ↦ h x * φ x) (Measure.haar (G := G)) :=
          (hc.mul hφ).integrable_of_hasCompactSupport hcompact.mul_right
        have hiψ : Integrable (fun x ↦ h x * ψ x) (Measure.haar (G := G)) :=
          (hc.mul hψ).integrable_of_hasCompactSupport hcompact.mul_right
        simp_rw [mul_sub]
        rw [integral_sub hiφ hiψ, sub_eq_zero]
        exact (hFφ _ (integrableHaarL1Representative G h hi)).symm.trans
          (hFψ _ (integrableHaarL1Representative G h hi)))
  funext x
  exact sub_eq_zero.mp (congrFun hzero x)

theorem exists_state_represents_unit_coefficient
    (π : StronglyContinuousUnitaryRepresentation.{u, u} G) (v : π.H) (hv : ‖v‖ = 1) :
    ∃ F : WeakDual ℂ (FullGroupCStarAlgebra G),
      F ∈ Toolkit.Tricks.Analysis.Normed.quasiStateSpace (FullGroupCStarAlgebra G) ∧
      RepresentsContinuousCoefficient G F (fun g ↦ inner ℂ v (π.op g v)) := by
  obtain ⟨F, hF, hFeval⟩ := exists_integrated_vectorQuasiState G π v (by rw [hv]; norm_num)
  refine ⟨F, hF, ?_⟩
  intro f hf
  rw [hFeval]
  change inner ℂ v (integratedForm G π
    (fullGroupCStarCompletionMap G
      (Submodule.mkQ (fullGroupCStarConstruction G).completion.nullSubmodule f)) v) = _
  rw [integratedForm_agrees]
  exact integratedL1Form_coefficient G π f hf v v


end Papers.PedersenFellMooreRanks
