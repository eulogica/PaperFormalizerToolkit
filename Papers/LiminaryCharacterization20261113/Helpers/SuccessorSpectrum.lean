module

public import Papers.LiminaryCharacterization20261113.Helpers.SuccessorSeparable

/-! # Spectral assembly for a positive recursive realization stage

The irreducible classification for a unitized c₀ sum gives preliminarity and
countability. Its one-point compactification correspondence supplies the topology
and identifies the component dimension weights.
-/

public section

namespace Papers.LiminaryCharacterization20261113

open Set Helpers

/-- If [each component algebra is of type I and all its irreducible representations are
finite dimensional](hyp:hD), then [the unitization of their c₀ sum has both properties](goal). -/
-- @node: unitization_c0Sum_isPreliminary
lemma unitization_c0Sum_isPreliminary (D : ℕ → BundledUnitalCStar)
    (hD : ∀ n, IsPreliminary (D n).1) :
    IsPreliminary (Unitization ℂ (c0Sum (fun n ↦ (D n).1))) := by
  have hf : FiniteWeight (dimensionWeight (Unitization ℂ (c0Sum (fun n ↦ (D n).1)))) := by
    intro t
    rcases unitization_spectrum_character_or_component D t with h | ⟨n, y, hy⟩
    · rw [h, dimensionWeight_characterRepresentation]
      exact ENat.one_ne_top
    · rw [← hy, unitizationSpectrumComponent_dimension]
      exact (hD n).2 y
  exact ⟨isTypeI_of_finiteWeight hf, hf⟩

/-- If [each component algebra has a countable spectrum](hyp:hD), then [the spectrum of
the unitization of their c₀ sum is countable](goal). -/
-- @node: unitization_c0Sum_spectrum_countable
lemma unitization_c0Sum_spectrum_countable (D : ℕ → BundledUnitalCStar)
    (hD : ∀ n, Countable (Spectrum (D n).1)) :
    Countable (Spectrum (Unitization ℂ (c0Sum (fun n ↦ (D n).1)))) := by
  have : ∀ n, Countable (Spectrum (D n).1) := hD
  have : Countable (OnePoint (Σ n, Spectrum (D n).1)) :=
    inferInstanceAs (Countable (Option (Σ n, Spectrum (D n).1)))
  exact (unitizationSpectrumParam_surjective D).countable

/-- If [each component algebra is nonzero and of type I, has only finite-dimensional
irreducible representations, and has compact Hausdorff spectrum](hyp:hD), then [the spectrum
of the unitization of their c₀ sum is homeomorphic to the one-point compactification of the
disjoint union of their spectra, with the scalar quotient character sent to infinity and
the dimension weight at each component point preserved](goal). -/
-- @node: unitization_c0Sum_spectrum_homeomorph
lemma unitization_c0Sum_spectrum_homeomorph (D : ℕ → BundledUnitalCStar)
    (hD : UnitizationSpectrumDomain D) :
    ∃ e : Spectrum (Unitization ℂ (c0Sum (fun n ↦ (D n).1))) ≃ₜ
        OnePoint (Σ n, Spectrum (D n).1),
      e (Quotient.mk _ (characterRepresentation (scalarQuotientCharacter
        (c0Sum (fun n ↦ (D n).1))))) = OnePoint.infty ∧
      ∀ n (y : Spectrum (D n).1),
        dimensionWeight _ (e.symm (↑(⟨n, y⟩ : Σ n, Spectrum (D n).1))) =
          dimensionWeight (D n).1 y := by
  let e : OnePoint (Σ n, Spectrum (D n).1) ≃ₜ
      Spectrum (Unitization ℂ (c0Sum (fun n ↦ (D n).1))) :=
    { unitizationSpectrumEquiv D with
      continuous_toFun := unitizationSpectrumEquiv_continuous D hD
      continuous_invFun := unitizationSpectrumEquiv_symm_continuous D }
  refine ⟨e.symm, ?_, ?_⟩
  · exact (unitizationSpectrumEquiv D).symm_apply_apply OnePoint.infty
  · intro n y
    exact unitizationSpectrumComponent_dimension D n y

/-- Suppose [the recursive choices are nondecreasing, lie strictly below each positive
countable stage, and have successor heights cofinal in that stage](hyp:hβ), [the current
stage is positive](hyp:hpos), and [it is countable](hyp:hα). If [each selected two-by-two
matrix component is nonzero and of type I, has only finite-dimensional irreducible
representations, and has compact Hausdorff spectrum](hyp:hD), and [each component spectrum
is countable](hyp:hC), then [the current realization is of type I with finite-dimensional
irreducible representations and countable compact Hausdorff spectrum, and its spectrum is
homeomorphic to the one-point compactification of the disjoint union of component spectra,
sending the distinguished point to infinity and preserving component dimension weights](goal). -/
-- @node: realization_positive_spectrum
lemma realization_positive_spectrum
    (β : Ordinal.{1} → ℕ → Ordinal.{1}) (hβ : CofinalChoice β)
    {α : Ordinal.{1}} (hpos : 0 < α) (hα : α < omegaOne)
    (hD : UnitizationSpectrumDomain
      (fun n ↦ matrixUnitalAlgebra (realizationAlgebra β hβ (β α n)) 2))
    (hC : ∀ n, Countable
      (Spectrum (matrixUnitalAlgebra (realizationAlgebra β hβ (β α n)) 2).1)) :
    IsPreliminary (realizationAlgebra β hβ α).1 ∧
      Countable (Spectrum (realizationAlgebra β hβ α).1) ∧
      T2Space (Spectrum (realizationAlgebra β hβ α).1) ∧
      CompactSpace (Spectrum (realizationAlgebra β hβ α).1) ∧
      ∃ e : Spectrum (realizationAlgebra β hβ α).1 ≃ₜ
          OnePoint (Σ n, Spectrum
            (matrixUnitalAlgebra (realizationAlgebra β hβ (β α n)) 2).1),
        e (distinguishedPoint hβ α) = OnePoint.infty ∧
        ∀ n (y : Spectrum (matrixUnitalAlgebra (realizationAlgebra β hβ (β α n)) 2).1),
          dimensionWeight _ (e.symm (↑(⟨n, y⟩ : Σ n, Spectrum
            (matrixUnitalAlgebra (realizationAlgebra β hβ (β α n)) 2).1))) =
            dimensionWeight (matrixUnitalAlgebra (realizationAlgebra β hβ (β α n)) 2).1 y := by
  let D := fun n ↦ matrixUnitalAlgebra (realizationAlgebra β hβ (β α n)) 2
  let P : PointedUnitalCStar → Prop := fun p ↦
    IsPreliminary p.1.1 ∧ Countable (Spectrum p.1.1) ∧
      T2Space (Spectrum p.1.1) ∧ CompactSpace (Spectrum p.1.1) ∧
      ∃ e : Spectrum p.1.1 ≃ₜ OnePoint (Σ n, Spectrum (D n).1),
        e (Quotient.mk _ (characterRepresentation p.2)) = OnePoint.infty ∧
        ∀ n (y : Spectrum (D n).1),
          dimensionWeight _ (e.symm (↑(⟨n, y⟩ : Σ n, Spectrum (D n).1))) =
            dimensionWeight (D n).1 y
  change P (pointedRealization β hβ α)
  rw [pointedRealization_positive β hβ hpos hα]
  obtain ⟨e, he, hw⟩ := unitization_c0Sum_spectrum_homeomorph D hD
  have : ∀ n, CompactSpace (Spectrum (D n).1) := fun n ↦ (hD n).2.2.1
  have : ∀ n, T2Space (Spectrum (D n).1) := fun n ↦ (hD n).2.2.2
  have : WeaklyLocallyCompactSpace (Σ n, Spectrum (D n).1) := by
    constructor
    rintro ⟨n, y⟩
    refine ⟨Set.range (Sigma.mk n), isCompact_range continuous_sigmaMk, ?_⟩
    exact isOpen_range_sigmaMk.mem_nhds ⟨y, rfl⟩
  exact ⟨unitization_c0Sum_isPreliminary D (fun n ↦ (hD n).2.1),
    unitization_c0Sum_spectrum_countable D hC,
    e.isEmbedding.t2Space, e.symm.compactSpace, e, he, hw⟩

end Papers.LiminaryCharacterization20261113
