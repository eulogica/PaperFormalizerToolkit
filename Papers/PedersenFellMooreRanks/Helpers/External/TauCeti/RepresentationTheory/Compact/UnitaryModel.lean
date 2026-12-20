/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Papers.PedersenFellMooreRanks.Helpers.External.TauCeti.Analysis.InnerProductSpace.Positive.Definite
public import Papers.PedersenFellMooreRanks.Helpers.External.TauCeti.RepresentationTheory.Compact.Unitarizable
public import Papers.PedersenFellMooreRanks.Helpers.External.TauCeti.RepresentationTheory.Continuous.Transport
public import Papers.PedersenFellMooreRanks.Helpers.External.TauCeti.RepresentationTheory.Continuous.Unitary.Basic

/-!
# Unitarizing finite-dimensional continuous representations (extracted theorem)

Adapted from TauCeti commit a6027b1d24fcb935c53bd5b50d11b40991cda418.
This paper-owned port retains the declarations needed by the SU(2) proof.
Module imports are rewritten for PaperFormalizerToolkit; the Lean 4.33.0 pin is retained.
-/

public section

open _root_.ContRepresentation

open MeasureTheory RCLike TauCeti
open scoped InnerProductSpace

namespace ContRepresentation

section Unitarization

variable {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]

private local instance instCompleteSpaceUnitaryModel : CompleteSpace V :=
  FiniteDimensional.complete 𝕜 V

/-- If [a representation of a compact group on a finite-dimensional inner product space is
continuous](hyp:hπ), then [there is an invertible continuous linear change of coordinates for
which every operator of the transported representation preserves the inner product](goal).

This is the unitarian trick in its usable form. Haar averaging supplies the invariant
positive-definite form `⟪S ·, ·⟫`; the automorphism `A` carrying the standard inner product to
that form (`TauCeti.exists_continuousLinearEquiv_inner_map_map`) conjugates the invariance of the
form into unitarity of `A⁻¹ ∘ π · ∘ A`. -/
theorem exists_isUnitary_congr (π : ContRepresentation 𝕜 G V) (hπ : Continuous π) :
    ∃ e : V ≃L[𝕜] V, IsUnitary (ContinuousLinearEquiv.congr e π) := by
  borelize G
  obtain ⟨A, hA⟩ := exists_continuousLinearEquiv_inner_map_map (π.gramOperator hπ)
    (π.isSymmetric_gramOperator hπ) fun _ hv ↦ π.re_inner_gramOperator_self_pos hπ hv
  -- The same standardization with the Gram operator on the second argument, which is the side
  -- `inner_gramOperator_map_map` states invariance of the averaged form on.
  have hA' : ∀ x y : V, ⟪A x, π.gramOperator hπ (A y)⟫_𝕜 = ⟪x, y⟫_𝕜 := fun x y ↦ by
    rw [← inner_conj_symm, hA, inner_conj_symm]
  have hunitary : ∀ (g : G) (x y : V), ⟪ContinuousLinearEquiv.congr A.symm π g x,
      ContinuousLinearEquiv.congr A.symm π g y⟫_𝕜 = ⟪x, y⟫_𝕜 := by
    intro g x y
    rw [ContinuousLinearEquiv.congr_apply, ContinuousLinearEquiv.congr_apply,
        ContinuousLinearEquiv.symm_symm,
      ← hA' (A.symm (π g (A x))) (A.symm (π g (A y))), ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply, π.inner_gramOperator_map_map hπ, hA']
  exact ⟨A.symm, (isUnitary_iff_norm_map _).mpr fun g ↦
    (LinearMap.norm_map_iff_inner_map_map _).mpr (hunitary g)⟩


end Unitarization
end ContRepresentation
