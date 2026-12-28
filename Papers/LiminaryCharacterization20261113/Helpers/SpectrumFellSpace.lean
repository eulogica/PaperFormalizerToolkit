module

public import Papers.LiminaryCharacterization20261113.Helpers.ClosedSpectrumBaire
public import Papers.LiminaryCharacterization20261113.Helpers.HomogeneousLocalTriviality
public import Papers.LiminaryCharacterization20261113.Helpers.SpectrumCountability
public import Papers.LiminaryCharacterization20261113.Helpers.SpectrumNorms

/-! # The spectrum of a separable type I algebra

The spectrum of a separable C*-algebra of type I is a Fell space. A closed two-sided ideal is
determined by its open subset of the spectrum, which is the spectrum of the ideal; the complement
of the open subset is the spectrum of the quotient. Both identifications preserve the dimension of
the representations.
-/

@[expose] public section

universe u

namespace Papers.LiminaryCharacterization20261113

open Set Topology Helpers

variable {A : Type u} [NonUnitalCStarAlgebra A]

/-- For [a type I algebra](hyp:hA), [distinct points of the spectrum are distinguished by an open
set](goal), since the kernel of a representation determines its class. -/
-- @node: spectrum_t0Space
theorem spectrum_t0Space (hA : IsTypeI A) : T0Space (Spectrum A) := by
  refine ⟨fun t s h ↦ (spectrumKernelMap_isHomeomorph A hA).injective (Subtype.ext ?_)⟩
  change algebraKernel t = algebraKernel s
  ext a
  exact not_iff_not.mp (h.mem_open_iff (isOpen_kernelOpen a))

/-- [The spectrum of a C*-algebra](goal) that [is separable](hyp:hSep) and [of type I](hyp:hA)
[is a Fell space](goal): it is second countable, locally compact and T0, and each of its closed
subspaces is a Baire space. -/
-- @node: spectrum_fellSpace
theorem spectrum_fellSpace (hSep : Separability A) (hA : IsTypeI A) : FellSpace (Spectrum A) :=
  ⟨spectrum_secondCountable_of_separable hSep, spectrum_locallyCompact,
    spectrum_fellHereditarilyBaire,
    spectrum_t0Space hA⟩

/-- [The set of points of the spectrum at which an ideal does not vanish is open](goal). -/
-- @node: isOpen_idealOpenSet
theorem isOpen_idealOpenSet (I : TwoSidedIdeal A) : IsOpen (idealOpenSet I) := by
  have h1 : idealOpenSet I = (dualIdealHull I)ᶜ := rfl
  rw [h1]
  exact (dualIdealHull_isClosed I).isOpen_compl

/-- [A closed ideal](hyp:hI) [is recovered from its open subset of the spectrum](goal): it consists
of the elements that vanish at every point outside that subset. -/
-- @node: idealOfSet_idealOpenSet_eq
theorem idealOfSet_idealOpenSet_eq (I : TwoSidedIdeal A) (hI : IsClosed (I : Set A)) :
    idealOfSet (idealOpenSet I) = I := by
  refine le_antisymm (fun a ha ↦ ?_) fun a ha ↦ ?_
  · suffices h : closedIdealQuotientMap I hI a = 0 from
      (closedIdealQuotientMap_eq_zero_iff I hI a).mp h
    refine eq_zero_of_forall_out_eq_zero fun t ↦ ?_
    have h1 := (quotientDualHomeomorph I hI t).2
    have h2 := idealOfSet_le_algebraKernel_of_not_mem (idealOpenSet I)
      (t := (quotientDualHomeomorph I hI t).1) (not_not.mpr h1) ha
    rw [quotientDualHomeomorph_apply_coe, algebraKernel_quotientDualMap] at h2
    have h3 : closedIdealQuotientMap I hI a ∈ algebraKernel t := h2
    rwa [← Quotient.out_eq t] at h3
  · refine mem_idealOfSet_of_forall fun t ht ↦ ?_
    have h1 : (I : Set A) ⊆ algebraKernel t := not_not.mp ht
    have h2 := h1 ha
    rwa [← Quotient.out_eq t] at h2

/-- For [a closed ideal](hyp:hI), [the spectrum of the ideal is homeomorphic to its open subset of
the spectrum by a map preserving the dimensions, and the spectrum of the quotient is homeomorphic
to the complement by a map preserving the dimensions](goal). -/
-- @node: ideal_quotient_spectra
theorem ideal_quotient_spectra (I : TwoSidedIdeal A) (hI : IsClosed (I : Set A)) :
    (∃ e : Spectrum (idealSubalgebra I hI) ≃ₜ idealOpenSet I,
      ∀ t, dimensionWeight A (e t).1 = dimensionWeight (idealSubalgebra I hI) t) ∧
    ∃ e : Spectrum (ClosedIdealQuotient I hI) ≃ₜ ((idealOpenSet I)ᶜ : Set (Spectrum A)),
      ∀ t, dimensionWeight A (e t).1 = dimensionWeight (ClosedIdealQuotient I hI) t := by
  have h1 : dualIdealHull I = ((idealOpenSet I)ᶜ : Set (Spectrum A)) := (compl_compl _).symm
  exact ⟨⟨idealDualHomeomorph I hI, representationDimension_idealDualHomeomorph I hI⟩,
    (quotientDualHomeomorph I hI).trans (Homeomorph.setCongr h1),
    representationDimension_quotientDualHomeomorph I hI⟩

end Papers.LiminaryCharacterization20261113
