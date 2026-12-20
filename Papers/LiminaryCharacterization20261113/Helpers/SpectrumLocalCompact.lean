module

public import Papers.LiminaryCharacterization20261113.Helpers.SpectrumCountability
public import Papers.LiminaryCharacterization20261113.Helpers.WeightedSeparation
public import Papers.LiminaryCharacterization20261113.Helpers.PedersenPointLocality

/-! # Local compactness of the representation spectrum -/

@[expose] public section

universe u

namespace Papers.LiminaryCharacterization20261113

open Set Helpers Topology TopologicalSpace

variable {A : Type u} [NonUnitalCStarAlgebra A]

/-- For [a Toolkit irreducible representation](hyp:π), the [corresponding paper
representation](goal) uses the same Hilbert space and action, with the nontriviality,
nondegeneracy, and irreducibility required by the paper's convention. -/
-- @node: toolkitIrreducibleToPaper
noncomputable def toolkitIrreducibleToPaper
    (π : Toolkit.Tricks.Analysis.Normed.IrreducibleRepresentation A) :
    HilbertRepresentation.{u, u} A := by
  classical
  have hnt : Nontrivial π.val.H := by
    by_contra h
    have : Subsingleton π.val.H := not_nontrivial_iff_subsingleton.mp h
    obtain ⟨a, ha⟩ := π.property.1
    exact ha (Subsingleton.elim _ _)
  have : Nontrivial π.val.H := hnt
  refine { H := π.val.H
           ρ := π.val.hom
           nontrivial := hnt
           nondegenerate := ?_
           irreducible := ?_ }
  · obtain ⟨x, hx⟩ := exists_ne (0 : π.val.H)
    have hd := π.dense_orbit_span x hx
    have hle : Submodule.span ℂ (Set.range fun a : A ↦ π.val.hom a x) ≤
        Submodule.span ℂ (Set.range fun p : A × π.val.H ↦ π.val.hom p.1 p.2) := by
      apply Submodule.span_mono
      rintro _ ⟨a, rfl⟩
      exact ⟨(a, x), rfl⟩
    apply top_unique
    intro y _
    exact (hd.mono hle) y
  · intro W hW hinv
    rcases π.property.2 ⟨W, hW⟩ hinv with h | h
    · left
      exact congrArg ClosedSubmodule.toSubmodule h
    · right
      exact congrArg ClosedSubmodule.toSubmodule h

/-- [Every point of the Toolkit primitive spectrum is the image of some unitary
equivalence class of irreducible representations under the primitive-kernel map](goal). -/
-- @node: spectrumToolkitKernel_surjective
lemma spectrumToolkitKernel_surjective :
    Function.Surjective (spectrumToolkitKernel (A := A)) := by
  intro p
  obtain ⟨π, hπ⟩ := p.property
  refine ⟨Quotient.mk _ (toolkitIrreducibleToPaper π), ?_⟩
  apply Subtype.ext
  exact hπ

/-- [The representation spectrum is locally compact: every point has a compact
neighborhood](goal). -/
-- @node: spectrum_locallyCompact
lemma spectrum_locallyCompact : _root_.LocallyCompactSpace (Spectrum A) := by
  have : _root_.LocallyCompactSpace
      (Toolkit.Tricks.Analysis.Normed.PrimitiveSpectrum A) :=
    Toolkit.Tricks.Analysis.Normed.primitiveSpectrum_locallyCompactSpace
  apply spectrumToolkitKernel_isInducing.locallyCompactSpace
  rw [spectrumToolkitKernel_surjective.range_eq]
  exact isClosed_univ.isLocallyClosed

/-- If [the dimension function is a weight, so the representation spectrum has a
countable basis and the sum of dimensions over all limits of a sequence is bounded by
the lower limit of its dimensions](hyp:hw), and [every representation class has finite
dimension](hyp:hf), [every singleton in the representation spectrum is closed](goal). -/
-- @node: spectrum_t1_of_finite_dimensionWeight
lemma spectrum_t1_of_finite_dimensionWeight (hw : IsWeight (dimensionWeight A))
    (hf : FiniteWeight (dimensionWeight A)) : T1Space (Spectrum A) := by
  apply t1Space_iff_specializes_imp_eq.mpr
  intro x y hxy
  apply eq_of_weight_tendsto_const (dimensionWeight A) hw.inequality (hf x)
    (dimensionWeight_pos y)
  exact Filter.Tendsto.mono_right tendsto_const_nhds (specializes_iff_nhds.mp hxy)

end Papers.LiminaryCharacterization20261113
