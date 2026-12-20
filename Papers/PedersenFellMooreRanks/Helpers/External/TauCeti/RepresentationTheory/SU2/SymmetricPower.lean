/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Papers.PedersenFellMooreRanks.Helpers.External.TauCeti.RepresentationTheory.ClassicalGroups.Diagonal
public import Papers.PedersenFellMooreRanks.Helpers.External.TauCeti.RepresentationTheory.ClassicalGroups.SymmetricPower
public import Papers.PedersenFellMooreRanks.Helpers.External.TauCeti.RepresentationTheory.SU2.Basic

/-!
# Symmetric-power SU(2) action and dimension (extracted prefix)

Adapted from TauCeti commit a6027b1d24fcb935c53bd5b50d11b40991cda418.
This paper-owned port retains only the declarations needed by the SU(2) proof.
Module imports are rewritten for PaperFormalizerToolkit; the Lean 4.33.0 pin is retained.
-/

public section

open Finset Matrix
open scoped TensorProduct

namespace TauCeti

/-! ### The symmetric powers of the standard representation -/

namespace SU2

/-- The [inclusion of the special unitary group in the group of invertible complex two-by-two
matrices](goal) sends each group element to its underlying matrix. -/
def toGL : SU2 →* GL (Fin 2) ℂ :=
  (Units.map (Submonoid.subtype _)).comp toUnits.toMonoidHom

/-- [Viewing a special unitary matrix as an invertible matrix leaves its matrix entries
unchanged](goal). -/
@[simp]
theorem coe_toGL (g : SU2) :
    (toGL g : Matrix (Fin 2) (Fin 2) ℂ) = (g : Matrix (Fin 2) (Fin 2) ℂ) := (rfl)

/-- [The torus element associated with a complex number of modulus one becomes the diagonal
invertible matrix with that number and its inverse on the diagonal](goal). -/
theorem toGL_torusHom (z : Circle) :
    toGL (torusHom z) = diagGL ![Circle.toUnits z, (Circle.toUnits z)⁻¹] := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [coe_toGL, coe_torusHom, diagGL_coe]
  fin_cases i <;> fin_cases j <;>
    simp [torusMatrix_apply_zero_zero, torusMatrix_apply_zero_one, torusMatrix_apply_one_zero,
      torusMatrix_apply_one_one, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne,
      Units.val_inv_eq_inv_val]

variable (d : ℕ)

/-- For [a nonnegative degree d](hyp:d), the [symmetric-power representation of the special
unitary group](goal) is the restriction of the degree-d symmetric-power representation of
invertible complex two-by-two matrices to the special unitary subgroup. -/
noncomputable def symPower : Representation ℂ SU2 (Sym[ℂ]^d (Fin 2 → ℂ)) :=
  (symPowerRep ℂ 2 d).comp toGL

/-- [The degree-d symmetric-power action of a special unitary element equals the symmetric-power
action of its image among invertible complex two-by-two matrices](goal). -/
@[simp]
theorem symPower_apply (g : SU2) : symPower d g = symPowerRep ℂ 2 d (toGL g) := (rfl)

/-- [A special unitary element acts on a pure symmetric tensor by multiplying each of its d
vector factors by the element's matrix](goal). -/
theorem symPower_apply_tprod (g : SU2) (v : Fin d → (Fin 2 → ℂ)) :
    symPower d g (⨂ₛ[ℂ] i, v i) = ⨂ₛ[ℂ] i, (g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v i := by
  simp only [symPower_apply, symPowerRep, Representation.symmetricPower_apply_tprod,
    stdRep_apply_apply, coe_toGL]

/-- [The degree-d symmetric power of the two-dimensional complex vector space has complex
dimension d + 1](goal). -/
@[simp]
theorem finrank_symPower : Module.finrank ℂ (Sym[ℂ]^d (Fin 2 → ℂ)) = d + 1 := by
  rw [SymmetricPower.finrank_eq, Module.finrank_fin_fun, Nat.multichoose_two]


end SU2
end TauCeti
