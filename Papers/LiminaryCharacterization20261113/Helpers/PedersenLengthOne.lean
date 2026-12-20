module

public import Papers.LiminaryCharacterization20261113.Helpers.LengthOne
public import Papers.LiminaryCharacterization20261113.Helpers.SpectrumLocalCompact
public import Papers.LiminaryCharacterization20261113.Helpers.ClosedSpectrumBaire
public import Toolkit.Staging.PedersenFellMooreRanksALemPrimitiveDualFellSpace.PrimitiveNormAttainment

/-! # The length-one criterion on the nonempty dual -/

@[expose] public section

universe u

namespace Papers.LiminaryCharacterization20261113

open Set Helpers

variable {A : Type u} [NonUnitalCStarAlgebra A]

-- @node: ofToolkitIrreducible
/-- For [a C*-algebra](hyp:A) and [a nonzero irreducible representation of it](hyp:π), this defines
[the same representation as a nondegenerate irreducible Hilbert representation](goal). -/
noncomputable def ofToolkitIrreducible
    (π : Toolkit.Tricks.Analysis.Normed.IrreducibleRepresentation A) :
    HilbertRepresentation.{u, u} A := by
  classical
  have hn : Nontrivial π.val.H := by
    by_contra hn
    have : Subsingleton π.val.H := not_nontrivial_iff_subsingleton.mp hn
    obtain ⟨a, ha⟩ := π.property.1
    exact ha (Subsingleton.elim _ _)
  refine
    { H := π.val.H
      ρ := π.val.hom
      nontrivial := hn
      nondegenerate := ?_
      irreducible := ?_ }
  · obtain ⟨v, hv⟩ := exists_ne (0 : π.val.H)
    have hd := Submodule.dense_iff_topologicalClosure_eq_top.mp (π.dense_orbit_span v hv)
    apply top_unique
    rw [← hd]
    apply Submodule.topologicalClosure_mono
    apply Submodule.span_mono
    rintro _ ⟨a, rfl⟩
    exact ⟨(a, v), rfl⟩
  · intro W hW hInv
    rcases π.property.2 ⟨W, hW⟩ hInv with h | h
    · exact Or.inl (congrArg ClosedSubmodule.toSubmodule h)
    · exact Or.inr (congrArg ClosedSubmodule.toSubmodule h)

-- @node: nonempty_spectrum_of_nontrivial
/-- If [the algebra is nonzero](hyp:hA), then [its spectrum is nonempty](goal). -/
lemma nonempty_spectrum_of_nontrivial (hA : Nontrivial A) : Nonempty (Spectrum A) := by
  classical
  obtain ⟨a, ha⟩ := exists_ne (0 : A)
  have hpos : 0 < Metric.infDist a ((⊥ : TwoSidedIdeal A) : Set A) := by
    simpa using norm_pos_iff.mpr ha
  obtain ⟨p, _, _⟩ :=
    Toolkit.Tricks.Analysis.Normed.exists_primitiveQuotientNorm_eq_infDist ⊥ a hpos
  obtain ⟨π, _⟩ := p.property
  exact ⟨Quotient.mk _ (ofToolkitIrreducible π)⟩

-- @node: nontrivial_of_nonempty_spectrum
/-- If [the spectrum is nonempty](hyp:hn), then [the algebra is nonzero](goal). -/
lemma nontrivial_of_nonempty_spectrum (hn : Nonempty (Spectrum A)) : Nontrivial A := by
  classical
  obtain ⟨q⟩ := hn
  induction q using Quotient.inductionOn with
  | h π =>
    have : Nontrivial π.H := π.nontrivial
    by_contra hA
    have : Subsingleton A := not_nontrivial_iff_subsingleton.mp hA
    have hz (a : A) : π.ρ a = 0 := by
      rw [Subsingleton.elim a 0, map_zero]
    have hspan :
        Submodule.span ℂ (Set.range fun p : A × π.H ↦ π.ρ p.1 p.2) = ⊥ := by
      apply le_antisymm
      · apply Submodule.span_le.mpr
        rintro _ ⟨⟨a, x⟩, rfl⟩
        simp [hz]
      · exact bot_le
    have hbot : (⊥ : Submodule ℂ π.H) = ⊤ := by
      simpa [hspan] using π.nondegenerate
    exact bot_ne_top hbot

-- @node: pedersenLength_eq_one_iff_spectrum_nonempty
/-- If [the algebra is type I with finite-dimensional irreducible representations](hyp:hA)
and [its dimension function is a weight on a second-countable spectrum](hyp:hw), then
[its Pedersen length is one exactly when its spectrum is nonempty and its dimension
function is locally constant](goal). -/
lemma pedersenLength_eq_one_iff_spectrum_nonempty
    (hA : IsPreliminary A) (hw : IsWeight (dimensionWeight A)) :
    pedersenLength A = 1 ↔ Nonempty (Spectrum A) ∧
      IsLocallyConstant (dimensionWeight A) := by
  have : T1Space (Spectrum A) := spectrum_t1_of_finite_dimensionWeight hw hA.2
  have hX : PreliminarySpace (Spectrum A) (dimensionWeight A) :=
    ⟨hw.toSecondCountableTopology, spectrum_locallyCompact,
      spectrum_fellHereditarilyBaire, (show T0Space (Spectrum A) from inferInstance),
      hw.domain, hw.inequality,
      hA.2, dimensionWeight_pos⟩
  obtain ⟨α, _, hα⟩ := weightDerivative_exhausts_countable (dimensionWeight A) hX
  exact spaceLength_eq_one_iff (dimensionWeight A) dimensionWeight_pos ⟨α, hα⟩

-- @node: pedersenLength_eq_one_iff
/-- If [the algebra is type I with finite-dimensional irreducible representations](hyp:hA)
and [its dimension function is a weight on a second-countable spectrum](hyp:hw), then
[its Pedersen length is one exactly when the algebra is nonzero and its dimension
function is locally constant](goal). -/
lemma pedersenLength_eq_one_iff
    (hA : IsPreliminary A) (hw : IsWeight (dimensionWeight A)) :
    pedersenLength A = 1 ↔ Nontrivial A ∧ IsLocallyConstant (dimensionWeight A) := by
  rw [pedersenLength_eq_one_iff_spectrum_nonempty hA hw]
  exact and_congr ⟨nontrivial_of_nonempty_spectrum, nonempty_spectrum_of_nontrivial⟩ Iff.rfl

end Papers.LiminaryCharacterization20261113
