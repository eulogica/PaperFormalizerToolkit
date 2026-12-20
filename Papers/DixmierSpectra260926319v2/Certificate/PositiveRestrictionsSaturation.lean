module

public import Mathlib.Dynamics.Ergodic.Action.Basic
public import Mathlib.MeasureTheory.Group.Action
public import Papers.DixmierSpectra260926319v2.Certificate.PositiveRestrictionsExtension

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.PositiveRestrictions

open MeasureTheory Set Filter

variable {G X : Type*} [Group G] [MulAction G X] [Countable G]
  [MeasurableSpace X] {μ : Measure X}

/-- In an ergodic, measure-preserving countable group action, a measurable set of positive measure
has conull group saturation. -/
theorem groupOrbitSaturation_conull [MeasurableConstSMul G X] [ErgodicSMul G X μ]
    {S : Set X} (hS : MeasurableSet S) (hSpos : 0 < μ S) :
    μ (groupOrbitSaturation (G := G) S)ᶜ = 0 := by
  classical
  let Y : Set X := groupOrbitSaturation (G := G) S
  let enum := enumerationWithIdentity (G := G)
  have hEnum : Function.Surjective enum := enumerationWithIdentity_surjective
  have hSat : orbitSaturation enum S = Y := by
    dsimp [Y]
    exact orbitSaturation_eq_groupOrbitSaturation enum S hEnum
  have hMP (g : G) : MeasurePreserving (fun x : X => g • x) μ μ :=
    MeasureTheory.measurePreserving_smul g μ
  have hYmeas : MeasurableSet Y := by
    rw [← hSat]
    exact measurableSet_orbitSaturation enum S hS fun g => (hMP g).measurable
  have hYinv (g : G) : (fun x : X => g • x) ⁻¹' Y = Y := by
    rw [← hSat]
    ext x
    exact (orbitSaturation_smul_iff enum S hEnum g x).symm
  have hYinvAe (g : G) : (fun x : X => g • x) ⁻¹' Y =ᵐ[μ] Y := by
    rw [hYinv g]
    rfl
  have hYconst : Filter.EventuallyConst Y (ae μ) :=
    ErgodicSMul.aeconst_of_forall_preimage_smul_ae_eq hYmeas hYinvAe
  have hSsub : S ⊆ Y := by
    rintro x hx
    exact ⟨1, x, hx, by simp⟩
  rcases Filter.eventuallyConst_set.mp hYconst with hYfull | hYnull
  · change Y ∈ ae μ at hYfull
    exact MeasureTheory.mem_ae_iff.mp hYfull
  · have hYzero : μ Y = 0 :=
      MeasureTheory.measure_eq_zero_iff_ae_notMem.mpr hYnull
    have hSle : μ S ≤ μ Y := measure_mono hSsub
    rw [hYzero] at hSle
    exact False.elim ((not_lt_of_ge hSle) hSpos)

end Papers.DixmierSpectra260926319v2.Certificate.PositiveRestrictions

end
