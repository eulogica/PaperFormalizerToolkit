module

public import Papers.LiminaryCharacterization20261113.Helpers.SpectralStates
public import Papers.LiminaryCharacterization20261113.Helpers.UnitizationCharacter
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-! # Spectral values in irreducible representations

Pure zero-variance states give eigenvectors. Finite-dimensional representations
have finite eigenvalue sets, so a countable preliminary dual gives countable
selfadjoint spectra.
-/

@[expose] public section

namespace Papers.LiminaryCharacterization20261113

open Set Helpers

variable {A : Type} [CStarAlgebra A] [Nontrivial A]

/-- If [an algebra element is selfadjoint](hyp:hh) and [a complex number belongs to its
spectrum](hyp:hz), [there is an irreducible Hilbert-space representation with a nonzero
vector on which that element acts by multiplication by that number](goal). -/
-- @node: exists_irreducible_spectral_eigenvector
lemma exists_irreducible_spectral_eigenvector (h : A) (hh : IsSelfAdjoint h)
    (z : ℂ) (hz : z ∈ spectrum ℂ h) :
    ∃ π : HilbertRepresentation.{0, 0} A, ∃ v : π.H,
      v ≠ 0 ∧ π.ρ h v = z • v := by
  obtain ⟨f, hpure, hone, hzero⟩ := exists_pureState_zero_variance
    (h - algebraMap ℂ A z) (exists_spectral_quasiState h hh z hz)
  obtain ⟨π, v, _, hvector, hcyclic⟩ :=
    Toolkit.Tricks.Analysis.Normed.exists_cyclicRepresentation_of_quasiState f hpure.2.1
  have hirred := π.isIrreducible_of_isPureState f v hpure hvector hcyclic
  let σ := ofToolkitIrreducible ⟨π, hirred⟩
  have hv : v ≠ 0 := by
    intro hv
    have heq := hvector 1
    rw [hv, inner_zero_left, hone] at heq
    exact zero_ne_one heq
  have hsquare : inner ℂ (π.hom (h - algebraMap ℂ A z) v)
      (π.hom (h - algebraMap ℂ A z) v) = 0 := by
    calc
      _ = f (star (h - algebraMap ℂ A z) * (h - algebraMap ℂ A z)) := by
        simpa only [map_mul, map_star, mul_apply_eq_comp,
          ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
          using hvector (star (h - algebraMap ℂ A z) * (h - algebraMap ℂ A z))
      _ = 0 := hzero
  have hkill : π.hom (h - algebraMap ℂ A z) v = 0 := inner_self_eq_zero.mp hsquare
  have hunit : π.hom 1 = 1 := representation_map_one σ
  rw [map_sub, Algebra.algebraMap_eq_smul_one, map_smul, hunit] at hkill
  change π.hom h v - z • v = 0 at hkill
  refine ⟨σ, v, hv, ?_⟩
  exact sub_eq_zero.mp hkill

/-- For [an algebra element](hyp:a) and [a unitary equivalence class of irreducible
representations](hyp:t), the [associated eigenvalue set](goal) consists of the complex
numbers by which that element multiplies some nonzero vector in the chosen representative. -/
-- @node: irreducibleEigenvalues
noncomputable def irreducibleEigenvalues (a : A) (t : Spectrum A) : Set ℂ :=
  {z | ∃ v : t.out.H, v ≠ 0 ∧ t.out.ρ a v = z • v}

/-- If [a vector in an irreducible representation is nonzero](hyp:hv) and [an algebra
element acts on it by multiplication by a complex number](hyp:he), [that number belongs
to the element's eigenvalue set for the representation's unitary equivalence class](goal). -/
-- @node: mem_irreducibleEigenvalues_of_eigenvector
lemma mem_irreducibleEigenvalues_of_eigenvector (a : A)
    (π : HilbertRepresentation.{0, 0} A) (z : ℂ) (v : π.H)
    (hv : v ≠ 0) (he : π.ρ a v = z • v) :
    z ∈ irreducibleEigenvalues a (Quotient.mk _ π) := by
  have hequiv : (Quotient.out (Quotient.mk _ π : Spectrum A)).UnitaryEquivalent π :=
    Quotient.exact (Quotient.out_eq (Quotient.mk _ π : Spectrum A))
  obtain ⟨U, hU⟩ := hequiv
  refine ⟨U.symm v, fun h ↦ hv (by simpa using congrArg U h), ?_⟩
  apply U.injective
  rw [hU, U.apply_symm_apply, he, map_smul, U.apply_symm_apply]

/-- If [the algebra is type I and all its irreducible representations have finite
dimension](hyp:hA), [the eigenvalue set of any algebra element at any irreducible
representation class is finite](goal). -/
-- @node: irreducibleEigenvalues_finite
lemma irreducibleEigenvalues_finite (hA : IsPreliminary A) (a : A) (t : Spectrum A) :
    (irreducibleEigenvalues a t).Finite := by
  have hfin : FiniteDimensional ℂ t.out.H := by
    by_contra h
    have ht := hA.2 t
    rw [← t.out_eq] at ht
    change hilbertDimension t.out.H ≠ ⊤ at ht
    exact ht (by simp [hilbertDimension, h])
  apply (Module.End.finite_hasEigenvalue (t.out.ρ a).toLinearMap).subset
  rintro z ⟨v, hv, he⟩
  exact Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.mpr he, hv⟩

/-- If [the algebra is type I with finite-dimensional irreducible representations](hyp:hA)
and has countably many unitary equivalence classes of irreducible representations, then
for [a selfadjoint algebra element](hyp:hh), [its real spectrum is countable](goal). -/
-- @node: selfadjoint_spectrum_countable_of_countable_dual
lemma selfadjoint_spectrum_countable_of_countable_dual
    (hA : IsPreliminary A) [Countable (Spectrum A)] (h : A) (hh : IsSelfAdjoint h) :
    (spectrum ℝ h).Countable := by
  have hc : (⋃ t : Spectrum A, irreducibleEigenvalues h t).Countable :=
    Set.countable_iUnion fun t ↦ (irreducibleEigenvalues_finite hA h t).countable
  have hs : (spectrum ℂ h).Countable := hc.mono (by
    intro z hz
    obtain ⟨π, v, hv, he⟩ := exists_irreducible_spectral_eigenvector h hh z hz
    exact Set.mem_iUnion.mpr ⟨Quotient.mk _ π,
      mem_irreducibleEigenvalues_of_eigenvector h π z v hv he⟩)
  exact (hs.preimage Complex.ofReal_injective).mono (fun _ hz ↦ spectrum.algebraMap_mem ℂ hz)

end Papers.LiminaryCharacterization20261113
