module

public import Mathlib.Analysis.Normed.Group.Defs
public import Papers.DixmierSpectra260926319v2.Helpers.NormalStates

@[expose] public section

noncomputable section

namespace Papers.DixmierSpectra260926319v2.Certificate.CollapseS2Conjugation

open Toolkit.Foundations.Operator.Schatten
open Papers.DixmierSpectra260926319v2.Helpers.NormalStates

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SecondCountableTopology H]

abbrev unitaryOperator (U : H ≃ₗᵢ[ℂ] H) : BoundedOperator H :=
  U.toContinuousLinearEquiv.toContinuousLinearMap

/-- Right multiplication by a bounded operator, made linear through the faithful S₂ model. -/
def rightMultiplyLinear (hs : HilbertSchmidtIdeal H)
    (A : BoundedOperator H) : hs.Space →ₗ[ℂ] hs.Space where
  toFun x := hs.rightMultiply x A
  map_add' x y := by
    apply hs.injective
    calc
      hs.toOperator (hs.rightMultiply (x + y) A) =
          (hs.toOperator (x + y)).comp A := hs.rightMultiply_operator (x + y) A
      _ = (hs.toOperator x).comp A + (hs.toOperator y).comp A := by
        rw [map_add]
        ext z
        simp [ContinuousLinearMap.comp_apply]
      _ = hs.toOperator (hs.rightMultiply x A + hs.rightMultiply y A) := by
        rw [map_add, hs.rightMultiply_operator, hs.rightMultiply_operator]
  map_smul' c x := by
    apply hs.injective
    calc
      hs.toOperator (hs.rightMultiply (c • x) A) =
          (hs.toOperator (c • x)).comp A := hs.rightMultiply_operator (c • x) A
      _ = c • (hs.toOperator x).comp A := by
        rw [map_smul]
        ext z
        simp [ContinuousLinearMap.comp_apply]
      _ = hs.toOperator (c • hs.rightMultiply x A) := by
        rw [map_smul, hs.rightMultiply_operator]

/-- Conjugation by a unitary equivalence, represented by left and right ideal multiplication. -/
def conjugationLinear (hs : HilbertSchmidtIdeal H)
    (U : H ≃ₗᵢ[ℂ] H) : hs.Space →ₗ[ℂ] hs.Space :=
  (Papers.DixmierSpectra260926319v2.Helpers.NormalStates.leftMultiplyLinear hs
    (unitaryOperator U)).comp (rightMultiplyLinear hs (unitaryOperator U.symm))

@[simp] theorem conjugationLinear_apply (hs : HilbertSchmidtIdeal H)
    (U : H ≃ₗᵢ[ℂ] H) (x : hs.Space) :
    conjugationLinear hs U x =
      hs.leftMultiply (unitaryOperator U)
        (hs.rightMultiply x (unitaryOperator U.symm)) := by
  simp [conjugationLinear, rightMultiplyLinear,
    Papers.DixmierSpectra260926319v2.Helpers.NormalStates.leftMultiplyLinear,
    unitaryOperator]

/-- Conjugation by a unitary has inverse conjugation by its inverse. -/
theorem conjugationLinear_symm_left (hs : HilbertSchmidtIdeal H)
    (U : H ≃ₗᵢ[ℂ] H) (x : hs.Space) :
    conjugationLinear hs U.symm (conjugationLinear hs U x) = x := by
  apply hs.injective
  ext z
  simp [conjugationLinear_apply, hs.leftMultiply_operator,
    hs.rightMultiply_operator, ContinuousLinearMap.comp_apply]

theorem conjugationLinear_symm_right (hs : HilbertSchmidtIdeal H)
    (U : H ≃ₗᵢ[ℂ] H) (x : hs.Space) :
    conjugationLinear hs U (conjugationLinear hs U.symm x) = x := by
  apply hs.injective
  ext z
  simp [conjugationLinear_apply, hs.leftMultiply_operator,
    hs.rightMultiply_operator, ContinuousLinearMap.comp_apply]

/-- The conjugation map is a linear equivalence on the abstract Hilbert--Schmidt ideal. -/
def conjugationLinearEquiv (hs : HilbertSchmidtIdeal H)
    (U : H ≃ₗᵢ[ℂ] H) : hs.Space ≃ₗ[ℂ] hs.Space where
  toFun := conjugationLinear hs U
  invFun := conjugationLinear hs U.symm
  left_inv := conjugationLinear_symm_left hs U
  right_inv := conjugationLinear_symm_right hs U
  map_add' := (conjugationLinear hs U).map_add
  map_smul' := (conjugationLinear hs U).map_smul

theorem unitaryOperator_norm_le_one (U : H ≃ₗᵢ[ℂ] H) :
    ‖unitaryOperator U‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  change ‖U x‖ ≤ 1 * ‖x‖
  rw [one_mul, U.norm_map]

theorem conjugationLinear_norm_le (hs : HilbertSchmidtIdeal H)
    (U : H ≃ₗᵢ[ℂ] H) (x : hs.Space) :
    ‖conjugationLinear hs U x‖ ≤ ‖x‖ := by
  rw [conjugationLinear_apply]
  calc
    ‖hs.leftMultiply (unitaryOperator U)
        (hs.rightMultiply x (unitaryOperator U.symm))‖ ≤
        ‖unitaryOperator U‖ *
          ‖hs.rightMultiply x (unitaryOperator U.symm)‖ :=
      hs.leftMultiply_bound (unitaryOperator U) _
    _ ≤ ‖unitaryOperator U‖ *
        (‖x‖ * ‖unitaryOperator U.symm‖) := by
      exact mul_le_mul_of_nonneg_left
        (hs.rightMultiply_bound x (unitaryOperator U.symm)) (norm_nonneg _)
    _ ≤ 1 * (‖x‖ * 1) := by
      gcongr
      · exact unitaryOperator_norm_le_one U
      · exact unitaryOperator_norm_le_one U.symm
    _ = ‖x‖ := by ring

theorem conjugationLinear_norm_map (hs : HilbertSchmidtIdeal H)
    (U : H ≃ₗᵢ[ℂ] H) (x : hs.Space) :
    ‖conjugationLinear hs U x‖ = ‖x‖ := by
  apply le_antisymm (conjugationLinear_norm_le hs U x)
  have hInv := conjugationLinear_symm_left hs U x
  calc
    ‖x‖ = ‖conjugationLinear hs U.symm (conjugationLinear hs U x)‖ := by
      rw [hInv]
    _ ≤ ‖conjugationLinear hs U x‖ :=
      conjugationLinear_norm_le hs U.symm (conjugationLinear hs U x)

/-- Conjugation by a unitary is a unitary operator on every supplied Hilbert--Schmidt ideal.
This fixed-unitary statement is the algebraic fiber step; it does not yet construct the paper's
Borel cocycle or its induced operator on the L² field. -/
def conjugation_isometryEquiv (hs : HilbertSchmidtIdeal H)
    (U : H ≃ₗᵢ[ℂ] H) : hs.Space ≃ₗᵢ[ℂ] hs.Space where
  toLinearEquiv := conjugationLinearEquiv hs U
  norm_map' := conjugationLinear_norm_map hs U

/-- Specialization to the paper's canonical S₂ space; Palmer 9.1.32 supplies this ideal. -/
def schatten2_conjugation_isometryEquiv
    (U : H ≃ₗᵢ[ℂ] H) : Schatten2 H ≃ₗᵢ[ℂ] Schatten2 H :=
  conjugation_isometryEquiv (hsData H) U

end Papers.DixmierSpectra260926319v2.Certificate.CollapseS2Conjugation

end
