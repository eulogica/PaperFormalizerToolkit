/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Papers.PedersenFellMooreRanks.Helpers.External.TauCeti.RepresentationTheory.SU2.Irreducible
public import Papers.PedersenFellMooreRanks.Helpers.External.TauCeti.RepresentationTheory.Irreducible
public import Papers.PedersenFellMooreRanks.Helpers.External.TauCeti.Topology.Algebra.Module.FiniteDimension
public import Papers.PedersenFellMooreRanks.Helpers.External.TauCeti.Topology.Algebra.UnitaryGroup
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.RepresentationTheory.Continuous.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Continuous Hilbert-space symmetric-power model of SU(2) (extracted prefix)

Adapted from TauCeti commit a6027b1d24fcb935c53bd5b50d11b40991cda418.
This paper-owned port retains the declarations needed by the SU(2) proof.
Module imports are rewritten for PaperFormalizerToolkit; the Lean 4.33.0 pin is retained.
-/

public section

open Matrix
open scoped InnerProductSpace TensorProduct

namespace TauCeti

namespace SU2

variable (d : ℕ)

/-- For [a nonnegative integer degree d](hyp:d), the [weight-coordinate identification](goal)
is the complex linear bijection from the degree-d symmetric power of complex two-dimensional
space to complex (d+1)-dimensional Euclidean space that matches their weight and standard bases. -/
noncomputable def weightEquiv : Sym[ℂ]^d(Fin 2 → ℂ) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin (d + 1)) :=
  (weightBasis d).equiv (EuclideanSpace.basisFun (Fin (d + 1)) ℂ).toBasis (Equiv.refl _)

/-- For [a nonnegative integer degree d](hyp:d), the [symmetric-power model](goal) is the
representation of SU(2) on complex (d+1)-dimensional Euclidean space obtained by expressing
the degree-d symmetric power of its standard action in weight coordinates. -/
noncomputable def symPowerModel : ContRepresentation ℂ SU2 (EuclideanSpace ℂ (Fin (d + 1))) :=
  .ofMonoidHom
    { toFun g := LinearMap.toContinuousLinearMap ((weightEquiv d).conj (symPower d g))
      map_one' := by ext x; simp [LinearEquiv.conj_apply]
      map_mul' g h := by ext x; simp [LinearEquiv.conj_apply] }

/-- [The weight-coordinate identification in degree d sends the i-th weight vector to the
i-th standard basis vector](goal). -/
@[simp]
theorem weightEquiv_weightBasis (i : Fin (d + 1)) :
    weightEquiv d (weightBasis d i) = EuclideanSpace.single i 1 := by
  rw [weightEquiv, Module.Basis.equiv_apply, OrthonormalBasis.coe_toBasis,
    Equiv.refl_apply, EuclideanSpace.basisFun_apply]

/-- [The inverse weight-coordinate identification in degree d sends the i-th standard basis
vector to the i-th weight vector](goal). -/
@[simp]
theorem weightEquiv_symm_single (i : Fin (d + 1)) :
    (weightEquiv d).symm (EuclideanSpace.single i 1) = weightBasis d i :=
  (LinearEquiv.symm_apply_eq _).2 (weightEquiv_weightBasis d i).symm

/-- [Applying an SU(2) element to a vector in the degree-d model gives the same result as
converting the vector out of weight coordinates, applying the symmetric-power action, and
converting back](goal). -/
@[simp]
theorem symPowerModel_apply (g : SU2) (x : EuclideanSpace ℂ (Fin (d + 1))) :
    symPowerModel d g x = weightEquiv d (symPower d g ((weightEquiv d).symm x)) := (rfl)

/-! ### Continuity -/

private theorem continuous_mulVec (w : Fin 2 → ℂ) :
    Continuous fun g : SU2 ↦ (g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ w := by
  refine continuous_pi fun i ↦ ?_
  simp only [Matrix.mulVec, dotProduct]
  refine continuous_finsetSum _ fun j _ ↦ Continuous.mul ?_ continuous_const
  exact (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)

private theorem continuous_weightEquiv_symPower_tprod (v : Fin d → (Fin 2 → ℂ)) :
    Continuous fun g : SU2 ↦ weightEquiv d (symPower d g (⨂ₛ[ℂ] j, v j)) := by
  have hΦ : Continuous
      ((weightEquiv d).toLinearMap.compMultilinearMap (SymmetricPower.tprod ℂ)) :=
    MultilinearMap.continuous_of_finiteDimensional _
  have hv : Continuous fun g : SU2 ↦ fun j ↦ (g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v j :=
    continuous_pi fun j ↦ continuous_mulVec (v j)
  exact (hΦ.comp hv).congr fun g ↦ by simp

private theorem continuous_weightEquiv_symPower (x : Sym[ℂ]^d(Fin 2 → ℂ)) :
    Continuous fun g : SU2 ↦ weightEquiv d (symPower d g x) := by
  have hb : ∀ i : Fin (d + 1),
      Continuous fun g : SU2 ↦ weightEquiv d (symPower d g (weightBasis d i)) := fun i ↦ by
    obtain ⟨f, hf⟩ := exists_weightBasis_eq_tprod d i
    rw [hf]
    exact continuous_weightEquiv_symPower_tprod d _
  have hx : (fun g : SU2 ↦ weightEquiv d (symPower d g x)) =
      fun g : SU2 ↦ ∑ i, (weightBasis d).repr x i •
        weightEquiv d (symPower d g (weightBasis d i)) := by
    funext g
    calc weightEquiv d (symPower d g x)
        = weightEquiv d (symPower d g (∑ i, (weightBasis d).repr x i • weightBasis d i)) := by
          rw [(weightBasis d).sum_repr x]
      _ = ∑ i, (weightBasis d).repr x i • weightEquiv d (symPower d g (weightBasis d i)) := by
          simp only [map_sum, map_smul]
  rw [hx]
  exact continuous_finsetSum _ fun i _ ↦
    (continuous_const_smul ((weightBasis d).repr x i)).comp (hb i)

/-- [The operators of the degree-d symmetric-power model depend continuously on the SU(2)
group element in operator norm](goal).

A pure symmetric tensor moves multilinearly in its factors, and multilinear maps on these
finite-dimensional spaces are continuous. -/
theorem continuous_symPowerModel : Continuous (symPowerModel d) :=
  continuous_clm_apply.2 fun y ↦ by
    simpa using continuous_weightEquiv_symPower d ((weightEquiv d).symm y)

/-! ### What the model inherits -/

/-- For [a nonnegative integer degree d](hyp:d), the [equivalence from the symmetric-power
representation to its Euclidean model](goal) is the weight-coordinate identification,
which intertwines the two SU(2) actions. -/
noncomputable def symPowerModelEquiv : (symPower d).Equiv (symPowerModel d).toRepresentation :=
  Representation.Equiv.mk (weightEquiv d) fun g ↦ LinearMap.ext fun v ↦ by
    simp [_root_.ContRepresentation.toMonoidHom_apply]

/-- [The complex linear bijection underlying the degree-d representation equivalence is the
weight-coordinate identification](goal). -/
@[simp]
theorem symPowerModelEquiv_toLinearEquiv :
    (symPowerModelEquiv d).toLinearEquiv = weightEquiv d := by
  rw [symPowerModelEquiv, Representation.Equiv.toLinearEquiv_mk']

/-- [The degree-d representation equivalence sends every symmetric tensor to its weight
coordinates](goal). -/
@[simp]
theorem symPowerModelEquiv_apply (x : Sym[ℂ]^d(Fin 2 → ℂ)) :
    symPowerModelEquiv d x = weightEquiv d x := by
  rw [symPowerModelEquiv, Representation.Equiv.mk_apply]

/-- [The degree-d symmetric-power model of SU(2) has a nonzero representation space and no
invariant complex linear subspaces other than zero and the whole space](goal). -/
theorem isIrreducible_symPowerModel :
    Representation.IsIrreducible (symPowerModel d).toRepresentation :=
  Representation.isIrreducible_of_linearEquiv (weightEquiv d)
    (fun g v ↦ by simp [_root_.ContRepresentation.toMonoidHom_apply])
    (isIrreducible_symPower d)


end SU2
end TauCeti
