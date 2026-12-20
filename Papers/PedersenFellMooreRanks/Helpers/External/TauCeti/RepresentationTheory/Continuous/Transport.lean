/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Continuous.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
public import Papers.PedersenFellMooreRanks.Helpers.External.TauCeti.RepresentationTheory.Irreducible

/-!
# Conjugating continuous representations (extracted prefix)

Adapted from TauCeti commit a6027b1d24fcb935c53bd5b50d11b40991cda418.
This paper-owned port retains the declarations needed by the SU(2) proof.
Module imports are rewritten for PaperFormalizerToolkit; the Lean 4.33.0 pin is retained.
-/

public section

open ContRepresentation


namespace ContinuousLinearEquiv

section Congr

variable {𝕜 G V W : Type*} [NormedField 𝕜] [Monoid G] [TopologicalSpace G]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]

/-- Given [an invertible continuous linear map between two normed spaces](hyp:e) and
[a representation on the first space](hyp:π), the [transported representation on the second
space](goal) acts by taking a vector back through the map, applying the original action, and
then mapping forward again. -/
noncomputable def congr (e : V ≃L[𝕜] W) (π : ContRepresentation 𝕜 G V) :
    ContRepresentation 𝕜 G W :=
  .ofMonoidHom
    { toFun g := e.conjContinuousAlgEquiv (π g)
      map_one' := by simp
      map_mul' g h := by rw [map_mul, map_mul] }

omit [TopologicalSpace G] in
/-- [The transported action on a vector equals the result of mapping it back through the
change of coordinates, applying the original action, and mapping forward again](goal). -/
theorem congr_apply (e : V ≃L[𝕜] W) (π : ContRepresentation 𝕜 G V) (g : G) (x : W) :
    congr e π g x = e (π g (e.symm x)) :=
  (rfl)

omit [TopologicalSpace G] in
/-- [The operator-valued function of the transported representation sends each group element
to the conjugate of its original action operator under the change of coordinates](goal). -/
@[simp]
theorem coe_congr (e : V ≃L[𝕜] W) (π : ContRepresentation 𝕜 G V) :
    ⇑(congr e π) = fun g ↦ e.conjContinuousAlgEquiv (π g) := by
  funext g
  apply ContinuousLinearMap.ext
  intro x
  exact congr_apply e π g x

/-- If [the original operator-valued representation is continuous](hyp:hπ), then [the
representation transported through an invertible continuous linear map is continuous](goal). -/
theorem continuous_congr (e : V ≃L[𝕜] W) {π : ContRepresentation 𝕜 G V} (hπ : Continuous π) :
    Continuous (congr e π) :=
  (map_continuous e.conjContinuousAlgEquiv).comp hπ

omit [TopologicalSpace G] in
/-- If [the original representation is irreducible](hyp:hπ), then [the representation
transported through an invertible continuous linear map is irreducible](goal). -/
theorem isIrreducible_congr (e : V ≃L[𝕜] W) {π : ContRepresentation 𝕜 G V}
    (hπ : π.toRepresentation.IsIrreducible) : (congr e π).toRepresentation.IsIrreducible :=
  Representation.isIrreducible_of_linearEquiv (e : V ≃ₗ[𝕜] W)
    (fun g v ↦ by simp [_root_.ContRepresentation.toMonoidHom_apply]) hπ


end Congr
end ContinuousLinearEquiv
