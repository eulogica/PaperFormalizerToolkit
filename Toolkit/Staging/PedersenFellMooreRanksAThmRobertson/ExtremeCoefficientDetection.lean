module

public import Toolkit.Staging.PedersenFellMooreRanksAThmRobertson.CoefficientStateLinearity
public import Toolkit.Staging.PedersenFellMooreRanksAThmRobertson.PureTranslatedElementDetection

/-! Private assembly candidate for the detecting extreme continuous coefficient. -/

@[expose] public section

universe u

open MeasureTheory
open Toolkit.Tricks.Topology

namespace Papers.PedersenFellMooreRanks

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G]

local instance canonicalMeasurableSpace : MeasurableSpace G := borel G
local instance canonicalBorelSpace : BorelSpace G := ⟨rfl⟩

theorem exists_extreme_coefficient_of_pure_state_translate
    (g : G) (f : HaarL1 G) (F : WeakDual ℂ (GroupAlgebra G))
    (hPure : Toolkit.Tricks.Analysis.Normed.IsPureState F)
    (hFb : F (haarL1CStarMap G (haarL1LeftTranslate G g f) - haarL1CStarMap G f) ≠ 0) :
    ∃ ψ ∈ Set.extremePoints ℝ (normalizedContinuousPositiveDefiniteFunctions G), ψ g ≠ 1 := by
  obtain ⟨π, v, hvnorm, hveval, hcyclic, op, mapOne, mapMul, hUnitaryOps,
      stronglyContinuous, hintegrated⟩ :=
    exists_groupAction_of_cyclicToolkitRepresentation G F hPure.2.1
  let σ : StronglyContinuousUnitaryRepresentation.{u, u} G :=
    { H := π.H, op := op, map_one := mapOne, map_mul := mapMul,
      isUnitary := hUnitaryOps, stronglyContinuous := stronglyContinuous }
  let ρ : ContRepresentation ℂ G π.H :=
    ⟨{ toFun := σ.op, map_one' := σ.map_one, map_mul' := σ.map_mul }⟩
  have hUnitary (x : G) (w : π.H) : ‖ρ x w‖ = ‖w‖ :=
    ContinuousLinearMap.norm_map_of_mem_unitary
      (show σ.op x ∈ unitary (π.H →L[ℂ] π.H) from σ.isUnitary x) w
  have hv : v ≠ 0 := by
    intro hz
    apply hPure.1
    apply DFunLike.ext
    intro a
    change F a = 0
    simpa [hz] using (hveval a).symm
  let ξ : π.H := (‖v‖⁻¹ : ℝ) • v
  have hξ : ‖ξ‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hv
  let r : ℝ := ‖v‖ ^ 2
  have hr : 0 < r := sq_pos_of_pos (norm_pos_iff.mpr hv)
  have hr1 : r ≤ 1 := by
    dsimp only [r]
    rw [hvnorm]
    exact hPure.2.1.2
  let ψ : G → ℂ := fun x ↦ inner ℂ ξ (ρ x ξ)
  have hψ : ψ ∈ normalizedContinuousPositiveDefiniteFunctions G := by
    refine ⟨continuous_const.inner (σ.stronglyContinuous ξ), ?_,
      posSemidef_unitary_coefficient ρ hUnitary ξ⟩
    simp [ψ, inner_self_eq_norm_sq_to_K, hξ]
  have hscale (x : G) : r • ψ x = inner ℂ v (ρ x v) := by
    dsimp only [r, ψ, ξ]
    rw [(ρ x).map_smul_of_tower, inner_smul_left_eq_smul, inner_smul_right_eq_smul,
      smul_smul, smul_smul]
    have hn : ‖v‖ ^ 2 * ‖v‖⁻¹ * ‖v‖⁻¹ = 1 := by
      field_simp [norm_ne_zero_iff.mpr hv]
    rw [hn, one_smul]
  have hRepF : RepresentsContinuousCoefficient G F (r • ψ) := by
    intro k hk
    rw [← hveval, ← hintegrated]
    change inner ℂ v (integratedForm G σ
      (fullGroupCStarCompletionMap G
        (Submodule.mkQ (fullGroupCStarConstruction G).completion.nullSubmodule k)) v) = _
    rw [integratedForm_agrees, integratedL1Form_coefficient G σ k hk v v]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x ↦ by
      change hk.toFun x * inner ℂ v (ρ x v) = hk.toFun x * (r • ψ x)
      rw [hscale]
  refine ⟨ψ, extreme_coefficient_of_scaled_pure_state G F hPure ψ hψ r hr hr1 hRepF, ?_⟩
  intro hψg
  have hFixedξ : ρ g ξ = ξ := by
    have heq : inner ℂ ξ (ρ g ξ) = 1 := hψg
    have hnorm := norm_sub_sq (𝕜 := ℂ) ξ (ρ g ξ)
    rw [hξ, hUnitary g ξ, hξ, heq] at hnorm
    have hz : ξ - ρ g ξ = 0 := by
      norm_num at hnorm
      exact hnorm
    exact (sub_eq_zero.mp hz).symm
  have hFixedv : ρ g v = v := by
    apply smul_right_injective π.H (inv_ne_zero (norm_ne_zero_iff.mpr hv))
    simpa only [ξ, (ρ g).map_smul_of_tower] using hFixedξ
  have hInner (w : π.H) : inner ℂ v (ρ g w) = inner ℂ v w := by
    have heq := (LinearMap.norm_map_iff_inner_map_map (ρ g)).mp (hUnitary g) v w
    rwa [hFixedv] at heq
  have hj (k : HaarL1 G) : integratedForm G σ (haarL1CStarMap G k) =
      integratedL1Form G σ k := integratedForm_agrees G σ k
  apply hFb
  rw [← hveval, ← hintegrated, map_sub, sub_apply, inner_sub_right,
    hj, hj, integratedL1Form_leftTranslate, mul_apply_eq_comp]
  change inner ℂ v (ρ g (integratedL1Form G σ f v)) -
    inner ℂ v (integratedL1Form G σ f v) = 0
  rw [hInner, sub_self]

end Papers.PedersenFellMooreRanks

namespace Toolkit.Tricks.Topology

theorem exists_extreme_positiveDefinite_detecting_from_pure_states
    {G : Type u} [hGroup : Group G] [hTop : TopologicalSpace G]
    [hG : IsTopologicalGroup G] [hHaus : T2Space G] [hLC : LocallyCompactSpace G]
    (φ : G → ℂ) (hφ : φ ∈ normalizedContinuousPositiveDefiniteFunctions G)
    (g : G) (hDetect : φ g ≠ 1) :
    ∃ ψ ∈ Set.extremePoints ℝ (normalizedContinuousPositiveDefiniteFunctions G),
      ψ g ≠ 1 := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  obtain ⟨f, F, hPure, hFb⟩ :=
    Papers.PedersenFellMooreRanks.exists_pure_state_detecting_translate G φ hφ g hDetect
  exact Papers.PedersenFellMooreRanks.exists_extreme_coefficient_of_pure_state_translate
    G g f F hPure hFb


end Toolkit.Tricks.Topology
