/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Character
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# The standard representation of the general linear group

This file defines the tautological representation of `GL n k` on column vectors, together with
its finite-dimensional and dual forms.  Its action and character are identified with matrix-vector
multiplication and the matrix trace.

## Main definitions

* `TauCeti.stdRep`: the standard representation of `GL n k`.
* `TauCeti.stdFDRep`: the standard representation as a finite-dimensional representation.
* `TauCeti.stdDualRep`: the contragredient of the standard representation.
-/

public section

open Matrix

universe u

namespace TauCeti

variable (k : Type u) (n : ℕ)

section CommSemiring

variable [CommSemiring k]

/-- For [a commutative scalar semiring](hyp:k) and [a dimension](hyp:n), the
[standard representation of the invertible matrices](goal) acts on column vectors by
matrix-vector multiplication. -/
def stdRep : Representation k (GL (Fin n) k) (Fin n → k) :=
  (Matrix.toLinAlgEquiv' (R := k) (n := Fin n)).toAlgHom.toMonoidHom'.comp
    (Units.coeHom _)

/-- [The linear map assigned to an invertible matrix by the standard representation is
the map given by multiplication of column vectors by that matrix](goal). -/
@[simp]
theorem stdRep_apply (g : GL (Fin n) k) :
    stdRep k n g = Matrix.mulVecLin (g : Matrix (Fin n) (Fin n) k) :=
  LinearMap.ext (Matrix.toLinAlgEquiv'_apply (g : Matrix (Fin n) (Fin n) k))

/-- [Applying the standard representation of an invertible matrix to a vector gives the
matrix-vector product](goal). -/
theorem stdRep_apply_apply (g : GL (Fin n) k) (v : Fin n → k) :
    stdRep k n g v = (g : Matrix (Fin n) (Fin n) k) *ᵥ v := by
  rw [stdRep_apply, Matrix.mulVecLin_apply]

-- keep: Preserve stdRep_injective as public API of the recorded TauCeti proof-source snapshot; it is deliberately retained with its provenance and license even though this run has no current caller.
/-- [Two invertible matrices with the same action in the standard representation are
equal](goal). -/
theorem stdRep_injective : Function.Injective (stdRep k n) :=
  fun _ _ h => Units.ext (Matrix.toLinAlgEquiv'.injective h)

/-- For [a commutative scalar semiring](hyp:k) and [a dimension](hyp:n), the
[dual standard representation](goal) acts on linear functionals by composing them with
the action of the inverse matrix. -/
noncomputable def stdDualRep :
    Representation k (GL (Fin n) k) (Module.Dual k (Fin n → k)) :=
  (stdRep k n).dual

/-- [The dual standard action of an invertible matrix is the transpose, on linear
functionals, of multiplication by the inverse matrix](goal). -/
@[simp]
theorem stdDualRep_apply (g : GL (Fin n) k) :
    stdDualRep k n g =
      Module.Dual.transpose (R := k)
        (Matrix.mulVecLin ((g⁻¹ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k)) := by
  rw [stdDualRep, Representation.dual_apply, stdRep_apply]

end CommSemiring

section CommRing

variable [CommRing k]

/-- For [a commutative scalar ring](hyp:k) and [a dimension](hyp:n), the
[standard finite-dimensional representation](goal) is the action of invertible matrices
on column vectors, packaged with its finite-dimensional vector space. -/
noncomputable abbrev stdFDRep : FDRep k (GL (Fin n) k) :=
  FDRep.of (stdRep k n)

/-- For [a commutative scalar ring](hyp:k) and [a dimension](hyp:n), the
[dual standard finite-dimensional representation](goal) is the action on linear
functionals obtained from inverse matrices, packaged with its finite-dimensional space. -/
noncomputable abbrev stdDualFDRep : FDRep k (GL (Fin n) k) :=
  FDRep.of (stdDualRep k n)

end CommRing

section Field

variable [Field k]

/-- [The character of the standard representation at an invertible matrix equals the
trace of that matrix](goal). -/
@[simp]
theorem char_stdRep (g : GL (Fin n) k) :
    (stdRep k n).character g = Matrix.trace (g : Matrix (Fin n) (Fin n) k) := by
  rw [Representation.character, stdRep_apply, ← Matrix.toLin'_apply']
  exact Matrix.trace_toLin'_eq (g : Matrix (Fin n) (Fin n) k)

/-- [The character of the standard finite-dimensional representation at an invertible
matrix equals the trace of that matrix](goal). -/
@[simp]
theorem char_stdFDRep (g : GL (Fin n) k) :
    (stdFDRep k n).character g = Matrix.trace (g : Matrix (Fin n) (Fin n) k) := by
  simpa only [FDRep.character, FDRep.of_ρ', Representation.character] using
    char_stdRep k n g

/-- [The character of the dual standard representation at an invertible matrix equals
the trace of its inverse](goal). -/
@[simp]
theorem char_stdDualRep (g : GL (Fin n) k) : (stdDualRep k n).character g =
      Matrix.trace ((g⁻¹ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) := by
  rw [stdDualRep, Representation.char_dual, char_stdRep]

/-- [The character of the dual standard finite-dimensional representation at an invertible
matrix equals the trace of its inverse](goal). -/
@[simp]
theorem char_stdDualFDRep (g : GL (Fin n) k) : (stdDualFDRep k n).character g =
      Matrix.trace ((g⁻¹ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) := by
  simpa only [FDRep.character, FDRep.of_ρ', Representation.character] using
    char_stdDualRep k n g

end Field

end TauCeti
