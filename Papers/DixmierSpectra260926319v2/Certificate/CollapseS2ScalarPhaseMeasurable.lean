module
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
PF-041: measurable recovery of a scalar field from two measurable vector fields.

If `F z` is a scalar multiple of a nonzero `G z`, the scalar is recovered from the inner-product
coefficient `⟪G z, F z⟫ / ⟪G z, G z⟫`. This is a paper-side helper for the Borel scalar phase in
§4, Theorem 4.1, equation (4.4); it adds no literature axiom.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate.CollapseS2ScalarPhaseMeasurable

variable {α E : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The scalar recovered from `F z = c • G z` by the inner-product coefficient formula. -/
noncomputable def recoveredScalar (F G : α → E) (z : α) : ℂ :=
  inner ℂ (G z) (F z) * (inner ℂ (G z) (G z))⁻¹

/-- The recovered scalar is measurable when both vector fields are measurable. -/
theorem measurable_recoveredScalar [MeasurableSpace α] [MeasurableSpace E] [OpensMeasurableSpace E]
    [SecondCountableTopology E] {F G : α → E} (hF : Measurable F) (hG : Measurable G) :
    Measurable (recoveredScalar F G) := by
  exact (hG.inner hF).mul (hG.inner hG).inv

/-- The recovered scalar reproduces any pointwise scalar-multiple relation with a nonzero second
vector. -/
theorem recoveredScalar_smul {F G : α → E}
    (hpoint : ∀ z, ∃ c : ℂ, F z = c • G z) (hG : ∀ z, G z ≠ 0) :
    ∀ z, F z = recoveredScalar F G z • G z := by
  intro z
  obtain ⟨c, hc⟩ := hpoint z
  have hden : inner ℂ (G z) (G z) ≠ 0 := by
    rw [inner_self_ne_zero]
    exact hG z
  have hscalar : recoveredScalar F G z = c := by
    dsimp [recoveredScalar]
    rw [hc, inner_smul_right, mul_assoc, mul_inv_cancel₀ hden, mul_one]
  rw [hscalar]
  exact hc

/-- The combined measurable scalar-field statement used for the composition defect. -/
theorem measurable_recoveredScalar_and_smul [MeasurableSpace α] [MeasurableSpace E]
    [OpensMeasurableSpace E]
    [SecondCountableTopology E] {F G : α → E} (hF : Measurable F) (hGm : Measurable G)
    (hpoint : ∀ z, ∃ c : ℂ, F z = c • G z) (hG : ∀ z, G z ≠ 0) :
    Measurable (recoveredScalar F G) ∧ ∀ z, F z = recoveredScalar F G z • G z := by
  exact ⟨measurable_recoveredScalar hF hGm, recoveredScalar_smul hpoint hG⟩

end Papers.DixmierSpectra260926319v2.Certificate.CollapseS2ScalarPhaseMeasurable

end
