/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Algebra.Group.Pi.Units

/-!
# Invertible diagonal matrices (extracted prefix)

Adapted from TauCeti commit a6027b1d24fcb935c53bd5b50d11b40991cda418.
This paper-owned port retains only the declarations needed by the SU(2) proof.
Module imports are rewritten for PaperFormalizerToolkit; the Lean 4.33.0 pin is retained.
-/

public section

open Matrix

universe u

namespace TauCeti

variable {k : Type u} {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

section Semiring

variable [Semiring k]

/-- The [diagonal embedding](goal) sends families of invertible scalars to invertible diagonal
matrices and preserves multiplication. -/
def diagGL : (ι → kˣ) →* GL ι k :=
  (Units.map (Matrix.diagonalRingHom ι k).toMonoidHom).comp
    (MulEquiv.piUnits).symm.toMonoidHom

/-- [The matrix obtained by diagonally embedding a family of invertible scalars is the diagonal
matrix with those scalars as its diagonal entries](goal). -/
@[simp]
theorem diagGL_coe (t : ι → kˣ) :
    (diagGL t : Matrix ι ι k) = Matrix.diagonal fun i => (t i : k) := by
  rfl

/-- [An entry of the diagonally embedded matrix equals the corresponding scalar when its row
and column indices agree, and equals zero otherwise](goal). -/
@[simp]
theorem diagGL_apply (t : ι → kˣ) (i j : ι) :
    diagGL t i j = if i = j then (t i : k) else 0 := by
  rw [diagGL_coe, Matrix.diagonal_apply]


end Semiring
end TauCeti
