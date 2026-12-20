module
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseS2UnitaryCompositionScalarMeasurable

/-!
PF-043: the Borel scalar phase over `(g,h,x)` from a jointly Borel unitary field.

Given measurable group multiplication and a measurable action, the parameter maps for `(gh,x)` and
`(g,h•x)` are measurable, while `(h,x)` is a measurable coordinate projection. PF-042 then
constructs the scalar phase measurably from the pointwise composition defect and proves that it lies
on the unit circle. The selected field and defect remain explicit inputs.
-/

@[expose] public section

noncomputable section

namespace Papers.DixmierSpectra260926319v2.Certificate.CollapseS2GroupActionScalarPhase

open Papers.DixmierSpectra260926319v2.Certificate.CollapseS2UnitaryCompositionScalarMeasurable
open Papers.DixmierSpectra260926319v2.Certificate.CollapseS2StrongTopology

universe u v w

variable {Γ : Type u} [MeasurableSpace Γ] [Group Γ]
variable {X : Type v} [MeasurableSpace X] [MulAction Γ X]
variable {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SecondCountableTopology H]

local instance hilbertMeasurableSpace : MeasurableSpace H := borel H

local instance hilbertBorelSpace : BorelSpace H := ⟨rfl⟩

local instance strongTopology : TopologicalSpace (H ≃ₗᵢ[ℂ] H) :=
  TopologicalSpace.induced (fun U => strongUnitaryToPointwise U) inferInstance

local instance strongMeasurableSpace : MeasurableSpace (H ≃ₗᵢ[ℂ] H) :=
  borel (H ≃ₗᵢ[ℂ] H)

local instance strongBorelSpace : BorelSpace (H ≃ₗᵢ[ℂ] H) := ⟨rfl⟩

abbrev PhaseParameter (Γ : Type u) (X : Type v) := (Γ × Γ) × X

/-- Parameter map for the target intertwiner `U(g*h,x)`. -/
def targetIntertwinerParameter (z : PhaseParameter Γ X) : Γ × X :=
  (z.1.1 * z.1.2, z.2)

/-- Parameter map for the composite intertwiner `U(g,h•x) ∘ U(h,x)`. -/
def actionIntertwinerParameter (z : PhaseParameter Γ X) : Γ × X :=
  (z.1.1, z.1.2 • z.2)

/-- Parameter map for the second intertwiner `U(h,x)`. -/
def secondIntertwinerParameter (z : PhaseParameter Γ X) : Γ × X :=
  (z.1.2, z.2)

/-- The scalar coefficient for the composition defect at `(g,h,x)`. -/
noncomputable def groupActionScalarPhase (U : Γ × X → H ≃ₗᵢ[ℂ] H) (η : H)
    (z : PhaseParameter Γ X) : ℂ :=
  unitaryCompositionScalar
    (fun p => U (actionIntertwinerParameter p))
    (fun p => U (secondIntertwinerParameter p))
    (fun p => U (targetIntertwinerParameter p)) η z

/-- A jointly measurable unitary field has a measurable unit-modulus scalar composition phase,
provided group multiplication, the action, and the pointwise defect are measurable/supplied. -/
theorem measurable_groupActionScalarPhase {U : Γ × X → H ≃ₗᵢ[ℂ] H} (η : H)
    (hη : η ≠ 0) (hU : Measurable U)
    (hMul : Measurable (fun p : Γ × Γ => p.1 * p.2))
    (hAction : Measurable (fun p : Γ × X => p.1 • p.2))
    (hdefect : ∀ g h x, ∃ c : ℂ,
      U (g, h • x) (U (h, x) η) = c • U (g * h, x) η) :
    Measurable (groupActionScalarPhase U η) ∧
      (∀ z, ‖groupActionScalarPhase U η z‖ = 1) ∧
      ∀ g h x, U (g, h • x) (U (h, x) η) =
        groupActionScalarPhase U η ((g, h), x) • U (g * h, x) η := by
  have hSecondParameter : Measurable
      (fun z : PhaseParameter Γ X => secondIntertwinerParameter z) := by
    exact (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have hTargetParameter : Measurable
      (fun z : PhaseParameter Γ X => targetIntertwinerParameter z) := by
    change Measurable (fun z : PhaseParameter Γ X => (z.1.1 * z.1.2, z.2))
    exact (hMul.comp measurable_fst).prodMk measurable_snd
  have hActionParameter : Measurable
      (fun z : PhaseParameter Γ X => actionIntertwinerParameter z) := by
    change Measurable (fun z : PhaseParameter Γ X => (z.1.1, z.1.2 • z.2))
    exact (measurable_fst.comp measurable_fst).prodMk (hAction.comp hSecondParameter)
  have hActionField : Measurable (fun z => U (actionIntertwinerParameter z)) :=
    hU.comp hActionParameter
  have hSecondField : Measurable (fun z => U (secondIntertwinerParameter z)) :=
    hU.comp hSecondParameter
  have hTargetField : Measurable (fun z => U (targetIntertwinerParameter z)) :=
    hU.comp hTargetParameter
  have hPointwise : ∀ z : PhaseParameter Γ X, ∃ c : ℂ,
      U (actionIntertwinerParameter z) (U (secondIntertwinerParameter z) η) =
        c • U (targetIntertwinerParameter z) η := by
    rintro ⟨⟨g, h⟩, x⟩
    exact hdefect g h x
  have hRecovered := measurable_unitaryCompositionScalar_and_smul η hη
    hActionField hSecondField hTargetField hPointwise
  have hUnit := unitaryCompositionScalar_norm η hη
    hActionField hSecondField hTargetField hPointwise
  refine ⟨?_, ?_, ?_⟩
  · exact hRecovered.1
  · intro z
    exact hUnit z
  · intro g h x
    simpa [groupActionScalarPhase, actionIntertwinerParameter,
      secondIntertwinerParameter, targetIntertwinerParameter] using
      hRecovered.2 ((g, h), x)

end Papers.DixmierSpectra260926319v2.Certificate.CollapseS2GroupActionScalarPhase

end

end
