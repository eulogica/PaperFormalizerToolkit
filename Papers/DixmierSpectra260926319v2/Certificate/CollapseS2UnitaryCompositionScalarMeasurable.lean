module
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseS2ScalarPhaseMeasurable
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseS2StrongTopology

/-!
PF-042: recover a measurable composition-defect scalar from a Borel field of unitaries.

The strong-operator topology makes evaluation and joint evaluation continuous. Therefore, for
measurable unitary fields `U`, `V`, and `W`, the vector fields `z ↦ U z (V z η)` and `z ↦ W z η`
are measurable. PF-041 then recovers the pointwise scalar defect measurably. This module assumes
the pointwise defect relation; it does not construct the paper's selected intertwiner field.
-/

@[expose] public section

noncomputable section

namespace Papers.DixmierSpectra260926319v2.Certificate.CollapseS2UnitaryCompositionScalarMeasurable

open Papers.DixmierSpectra260926319v2.Certificate.CollapseS2ScalarPhaseMeasurable
open Papers.DixmierSpectra260926319v2.Certificate.CollapseS2StrongTopology

universe u v

variable {α : Type u} [MeasurableSpace α]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SecondCountableTopology H]

local instance hilbertMeasurableSpace : MeasurableSpace H := borel H

local instance hilbertBorelSpace : BorelSpace H := ⟨rfl⟩

local instance strongTopology : TopologicalSpace (H ≃ₗᵢ[ℂ] H) :=
  TopologicalSpace.induced (fun U => strongUnitaryToPointwise U) inferInstance

local instance strongMeasurableSpace : MeasurableSpace (H ≃ₗᵢ[ℂ] H) :=
  borel (H ≃ₗᵢ[ℂ] H)

local instance strongBorelSpace : BorelSpace (H ≃ₗᵢ[ℂ] H) := ⟨rfl⟩

/-- The scalar recovered from the normalized coefficient of the composite against the reference
unitary. -/
noncomputable def unitaryCompositionScalar (U V W : α → H ≃ₗᵢ[ℂ] H) (η : H) (z : α) : ℂ :=
  recoveredScalar (fun t => U t (V t η)) (fun t => W t η) z

/-- Measurable unitary fields yield a measurable recovered scalar and the corresponding pointwise
composition relation, provided that relation holds pointwise and the reference vector is nonzero. -/
theorem measurable_unitaryCompositionScalar_and_smul {U V W : α → H ≃ₗᵢ[ℂ] H} (η : H)
    (hη : η ≠ 0) (hU : Measurable U) (hV : Measurable V) (hW : Measurable W)
    (hdefect : ∀ z, ∃ c : ℂ, U z (V z η) = c • W z η) :
    Measurable (unitaryCompositionScalar U V W η) ∧
      ∀ z, U z (V z η) = unitaryCompositionScalar U V W η z • W z η := by
  have hVη : Measurable (fun z => V z η) :=
    (strongUnitary_eval_continuous η).measurable.comp hV
  have hComposite : Measurable (fun z => U z (V z η)) :=
    strongUnitary_joint_eval_continuous.measurable.comp (hU.prodMk hVη)
  have hTarget : Measurable (fun z => W z η) :=
    (strongUnitary_eval_continuous η).measurable.comp hW
  have hTargetNe : ∀ z, W z η ≠ 0 := by
    intro z hz
    apply hη
    apply (W z).injective
    simpa using hz
  have h := measurable_recoveredScalar_and_smul hComposite hTarget hdefect hTargetNe
  refine ⟨?_, ?_⟩
  · exact h.1
  · exact h.2

/-- The recovered composition-defect scalar is unitary, since each of the three fields preserves
the norm of the nonzero reference vector. -/
theorem unitaryCompositionScalar_norm {U V W : α → H ≃ₗᵢ[ℂ] H} (η : H)
    (hη : η ≠ 0) (hU : Measurable U) (hV : Measurable V) (hW : Measurable W)
    (hdefect : ∀ z, ∃ c : ℂ, U z (V z η) = c • W z η) :
    ∀ z, ‖unitaryCompositionScalar U V W η z‖ = 1 := by
  obtain ⟨_, hcomposition⟩ :=
    measurable_unitaryCompositionScalar_and_smul η hη hU hV hW hdefect
  intro z
  have htarget : W z η ≠ 0 := by
    intro hz
    apply hη
    apply (W z).injective
    simpa using hz
  have hnorm : ‖U z (V z η)‖ = ‖W z η‖ := by
    calc
      ‖U z (V z η)‖ = ‖V z η‖ := (U z).norm_map _
      _ = ‖η‖ := (V z).norm_map _
      _ = ‖W z η‖ := ((W z).norm_map η).symm
  have hmul : ‖unitaryCompositionScalar U V W η z‖ * ‖W z η‖ = ‖W z η‖ := by
    calc
      ‖unitaryCompositionScalar U V W η z‖ * ‖W z η‖ =
          ‖unitaryCompositionScalar U V W η z • W z η‖ := by rw [norm_smul]
      _ = ‖U z (V z η)‖ := by rw [← hcomposition z]
      _ = ‖W z η‖ := hnorm
  have hpos : 0 < ‖W z η‖ := norm_pos_iff.mpr htarget
  nlinarith

end Papers.DixmierSpectra260926319v2.Certificate.CollapseS2UnitaryCompositionScalarMeasurable

end

end
