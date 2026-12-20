module

public import Papers.LiminaryCharacterization20261113.Helpers.UnitizationTopology

/-! # The spectrum of the scalar unitization of a countable direct sum -/

public section

namespace Papers.LiminaryCharacterization20261113

open Set Filter Helpers
open scoped Topology ENNReal ComplexOrder CStarAlgebra

-- @node: lem:unitization-spectrum
/-- Suppose a sequence of unital complex C*-algebras has [separable components](hyp:hSep),
[every irreducible representation of each component is nonzero and nondegenerate](hyp:hRep), and
[nontrivial components of type I with finite-dimensional irreducible representations
and compact Hausdorff spectra](hyp:hD). Then [the spectrum of the scalar unitization
of their c₀ direct sum is homeomorphic to the one-point compactification of the disjoint
union of their spectra: the scalar quotient character corresponds to infinity and has
dimension one, component representation dimensions are preserved, and every neighborhood
of infinity contains all points of all but finitely many components](goal). -/
lemma unitization_spectrum (D : ℕ → BundledUnitalCStar)
    (hSep : ∀ n, Separability (D n).1)
    (hRep : ∀ n, RepresentationsNondegenerate (D n).1)
    (hD : UnitizationSpectrumDomain D) :
    ∃ e : Spectrum (Unitization ℂ (c0Sum (fun n ↦ (D n).1))) ≃ₜ
      OnePoint (Σ n, Spectrum (D n).1),
      e (Quotient.mk _ (characterRepresentation
        (scalarQuotientCharacter (c0Sum (fun n ↦ (D n).1))))) = OnePoint.infty ∧
      dimensionWeight _ (e.symm OnePoint.infty) = 1 ∧
      (∀ n (t : Spectrum (D n).1),
        dimensionWeight _ (e.symm (↑(⟨n, t⟩ : Σ n, Spectrum (D n).1))) =
          dimensionWeight (D n).1 t) ∧
      ∀ V ∈ 𝓝 (OnePoint.infty : OnePoint (Σ n, Spectrum (D n).1)),
        ∀ᶠ n in cofinite, ∀ t : Spectrum (D n).1,
          (↑(⟨n, t⟩ : Σ n, Spectrum (D n).1) :
            OnePoint (Σ n, Spectrum (D n).1)) ∈ V := by
  suffices hidentification :
      ∃ e : Spectrum (Unitization ℂ (c0Sum (fun n ↦ (D n).1))) ≃ₜ
          OnePoint (Σ n, Spectrum (D n).1),
        e (Quotient.mk _ (characterRepresentation
          (scalarQuotientCharacter (c0Sum (fun n ↦ (D n).1))))) = OnePoint.infty ∧
        ∀ n (t : Spectrum (D n).1),
          dimensionWeight _ (e.symm (↑(⟨n, t⟩ : Σ n, Spectrum (D n).1))) =
            dimensionWeight (D n).1 t by
    obtain ⟨e, he, hdim⟩ := hidentification
    refine ⟨e, he, ?_, hdim, fun _ hV ↦ onePoint_sigma_eventually_whole_components hV⟩
    have hpoint := congrArg e.symm he
    have hdimpoint := congrArg (dimensionWeight _) hpoint
    have hcancel := congrArg (dimensionWeight _) (e.symm_apply_apply
      (Quotient.mk _ (characterRepresentation
        (scalarQuotientCharacter (c0Sum (fun n ↦ (D n).1))))))
    exact hdimpoint.symm.trans (hcancel.trans (dimensionWeight_characterRepresentation _))
  suffices htopology : Continuous (unitizationSpectrumEquiv D) ∧
      Continuous (unitizationSpectrumEquiv D).symm by
    let e : OnePoint (Σ n, Spectrum (D n).1) ≃ₜ
        Spectrum (Unitization ℂ (c0Sum (fun n ↦ (D n).1))) :=
      { unitizationSpectrumEquiv D with
        continuous_toFun := htopology.1
        continuous_invFun := htopology.2 }
    refine ⟨e.symm, ?_, ?_⟩
    · change (unitizationSpectrumEquiv D).symm
        ((unitizationSpectrumEquiv D) OnePoint.infty) = OnePoint.infty
      exact (unitizationSpectrumEquiv D).symm_apply_apply OnePoint.infty
    · intro n t
      change dimensionWeight _ (unitizationSpectrumComponent D n t) = _
      exact unitizationSpectrumComponent_dimension D n t
  exact ⟨unitizationSpectrumEquiv_continuous D hD,
    unitizationSpectrumEquiv_symm_continuous D⟩
      -- @realizes \infty(distinguished point in the unitization spectrum)

end Papers.LiminaryCharacterization20261113
