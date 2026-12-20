/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Instances.Matrix

/-!
# SU(2) and its diagonal circle (extracted prefix)

Adapted from TauCeti commit a6027b1d24fcb935c53bd5b50d11b40991cda418.
This paper-owned port retains only the declarations needed by the SU(2) proof.
Module imports are rewritten for PaperFormalizerToolkit; the Lean 4.33.0 pin is retained.
-/

public section

namespace TauCeti

/-- [SU(2)](goal) is the group of two-by-two complex unitary matrices with determinant one. -/
abbrev SU2 : Type := Matrix.specialUnitaryGroup (Fin 2) ℂ

namespace SU2

/-! ### The diagonal matrices `diag (z, z⁻¹)` -/

/-- For [a complex number z on the unit circle](hyp:z), the [torus matrix](goal) is the
two-by-two diagonal matrix with entries z and its reciprocal. -/
noncomputable def torusMatrix (z : Circle) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![(z : ℂ), ((z : ℂ))⁻¹]

/-- [The upper-left entry of the torus matrix at any unit-circle point z is z](goal). -/
@[simp]
theorem torusMatrix_apply_zero_zero (z : Circle) : torusMatrix z 0 0 = (z : ℂ) := by
  simp [torusMatrix]

/-- [The lower-right entry of the torus matrix at any unit-circle point z is its reciprocal](goal). -/
@[simp]
theorem torusMatrix_apply_one_one (z : Circle) : torusMatrix z 1 1 = ((z : ℂ))⁻¹ := by
  simp [torusMatrix]

/-- [The upper-right entry of the torus matrix at any unit-circle point is zero](goal). -/
@[simp]
theorem torusMatrix_apply_zero_one (z : Circle) : torusMatrix z 0 1 = 0 := by
  simp [torusMatrix]

/-- [The lower-left entry of the torus matrix at any unit-circle point is zero](goal). -/
@[simp]
theorem torusMatrix_apply_one_zero (z : Circle) : torusMatrix z 1 0 = 0 := by
  simp [torusMatrix]

/-- [The torus matrix at the unit-circle point one is the identity matrix](goal). -/
@[simp]
theorem torusMatrix_one : torusMatrix 1 = 1 := by
  rw [torusMatrix, ← Matrix.diagonal_one]
  congr 1
  ext i
  fin_cases i <;> simp

/-- [The torus matrix at the product of two unit-circle points is the product of their
torus matrices](goal). -/
@[simp]
theorem torusMatrix_mul (z w : Circle) :
    torusMatrix (z * w) = torusMatrix z * torusMatrix w := by
  rw [torusMatrix, torusMatrix, torusMatrix, Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  fin_cases i <;> simp [mul_comm]

/-- [The conjugate transpose of the torus matrix at a unit-circle point z is the torus
matrix at the reciprocal of z](goal). -/
@[simp]
theorem star_torusMatrix (z : Circle) : star (torusMatrix z) = torusMatrix z⁻¹ := by
  have hz : star (z : ℂ) = ((z : ℂ))⁻¹ := by simpa using (Circle.coe_inv_eq_conj z).symm
  rw [Matrix.star_eq_conjTranspose, torusMatrix, torusMatrix, Matrix.diagonal_conjTranspose]
  congr 1
  ext i
  fin_cases i <;> simp [hz]

/-- [The trace of the torus matrix at a unit-circle point z is z plus its reciprocal](goal). -/
@[simp]
theorem trace_torusMatrix (z : Circle) :
    (torusMatrix z).trace = (z : ℂ) + ((z : ℂ))⁻¹ := by
  rw [Matrix.trace_fin_two, torusMatrix_apply_zero_zero, torusMatrix_apply_one_one]

/-- [The determinant of the torus matrix at every unit-circle point is one](goal). -/
@[simp]
theorem det_torusMatrix (z : Circle) : (torusMatrix z).det = 1 := by
  rw [torusMatrix, Matrix.det_diagonal]
  simp [Fin.prod_univ_two]

/-- [The torus matrix at every unit-circle point belongs to SU(2)](goal). -/
theorem torusMatrix_mem (z : Circle) :
    torusMatrix z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨?_, det_torusMatrix z⟩
  rw [Matrix.mem_unitaryGroup_iff, star_torusMatrix, ← torusMatrix_mul, mul_inv_cancel,
    torusMatrix_one]

/-- [The torus matrix depends continuously on its unit-circle parameter](goal). -/
theorem continuous_torusMatrix : Continuous torusMatrix := by
  have hcoe : Continuous fun z : Circle => (z : ℂ) := continuous_subtype_val
  have hinv : Continuous fun z : Circle => ((z : ℂ))⁻¹ := hcoe.inv₀ fun z => z.coe_ne_zero
  refine Continuous.matrix_diagonal (continuous_pi fun i => ?_)
  fin_cases i
  · exact hcoe
  · exact hinv

/-! ### The maximal torus -/

/-- The [maximal-torus homomorphism](goal) sends each unit-circle point z to the element of
SU(2) with diagonal entries z and its reciprocal. -/
noncomputable def torusHom : Circle →* SU2 where
  toFun z := ⟨torusMatrix z, torusMatrix_mem z⟩
  map_one' := Subtype.ext torusMatrix_one
  map_mul' z w := Subtype.ext (torusMatrix_mul z w)

-- `(rfl)`, not `rfl`: the parenthesised form proves the accessor without requiring `torusHom` to
-- be `@[expose]`d, so the definition stays opaque downstream. Likewise below.
/-- [The matrix underlying the maximal-torus homomorphism at a unit-circle point z is
the torus matrix at z](goal). -/
@[simp]
theorem coe_torusHom (z : Circle) : (torusHom z : Matrix (Fin 2) (Fin 2) ℂ) = torusMatrix z := (rfl)

-- keep: Preserve continuous_torusHom as public API of the recorded TauCeti proof-source snapshot; it is deliberately retained with its provenance and license even though this run has no current caller.
/-- [The maximal-torus homomorphism from the unit circle into SU(2) is continuous](goal). -/
theorem continuous_torusHom : Continuous torusHom :=
  continuous_induced_rng.mpr continuous_torusMatrix


end SU2
end TauCeti
