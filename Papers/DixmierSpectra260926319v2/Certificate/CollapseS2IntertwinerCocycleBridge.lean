module
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseS2IntertwinerCocycle
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseS2L2CocyclePointwise

/-!
PF-036: assemble the conditional Borel projective-cocycle data from a jointly Borel unitary
intertwiner field with the scalar phase defect. The selector, intertwining equations, and derivation
of the phase defect from irreducibility and Schur's lemma remain separate obligations.
-/

@[expose] public section

noncomputable section

namespace Papers.DixmierSpectra260926319v2.Certificate.CollapseS2IntertwinerCocycleBridge

open Papers.DixmierSpectra260926319v2.Certificate.CollapseS2IntertwinerCocycle
open Papers.DixmierSpectra260926319v2.Certificate.CollapseS2L2CocyclePointwise
open Papers.DixmierSpectra260926319v2.Certificate.CollapseS2PhaseQuotient
open Papers.DixmierSpectra260926319v2.Certificate.CollapseS2StrongTopology
open MeasureTheory

universe u v w

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SecondCountableTopology H]
variable {Γ : Type v} [Group Γ] [MeasurableSpace Γ]
variable {X : Type w} [MeasurableSpace X] [MulAction Γ X]
variable {μ : Measure X} [IsProbabilityMeasure μ]

local instance strongTopology : TopologicalSpace (H ≃ₗᵢ[ℂ] H) :=
  TopologicalSpace.induced (fun U => strongUnitaryToPointwise U) inferInstance

/-- A jointly Borel unitary field with the scalar defect from equation (4.4) yields the Borel
projective cocycle used in equation (4.5). The normalization at the identity follows from the
cocycle identity in the projective group and is proved here rather than assumed. -/
def borelProjectiveCocycleOfIntertwinerField
    (U : Γ × X → H ≃ₗᵢ[ℂ] H)
    (hU : @Measurable (Γ × X) (H ≃ₗᵢ[ℂ] H)
      (MeasurableSpace.prod ‹MeasurableSpace Γ› ‹MeasurableSpace X›)
      (borel (H ≃ₗᵢ[ℂ] H)) U)
    (hMeasurePreserving : ∀ g : Γ,
      MeasurePreserving (fun x : X => g • x) μ μ)
    (hPhaseDefect : ∀ g h x,
      scalarPhaseRel (U (g * h, x)) (U (g, h • x) * U (h, x))) :
    BorelProjectiveCocycle (H := H) (Γ := Γ) (X := X) μ where
  value g x := projectiveField U (g, x)
  measurable_value := by
    intro g
    exact (measurable_projectiveField U hU).comp
      (measurable_const.prodMk measurable_id)
  measurePreserving := hMeasurePreserving
  cocycle_mul := by
    intro g h x
    exact (projectiveField_cocycle U hPhaseDefect g h x).symm
  normalized := by
    intro x
    have h := projectiveField_cocycle U hPhaseDefect 1 1 x
    have h' : projectiveField U (1, x) * projectiveField U (1, x) =
        projectiveField U (1, x) * 1 := by
      simpa using h
    exact mul_left_cancel h'

end Papers.DixmierSpectra260926319v2.Certificate.CollapseS2IntertwinerCocycleBridge

end
