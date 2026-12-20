module

public import Papers.DixmierSpectra260926319v2.Certificate.CollapseMatrixAverageContraction
public import Papers.DixmierSpectra260926319v2.Certificate.CollapseRepresentedMatrixAverage

/-!
# Invariance under the stage unitaries

The dual average commutes with the represented matrix units. Trace pairing
then gives invariance of the trace-class average under conjugation of its
input by a unitary from that matrix algebra.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

open scoped BigOperators CStarAlgebra
open Toolkit.Foundations.Operator.Schatten

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SecondCountableTopology H]
variable {d : ℕ}

private theorem representedMatrixUnit_mul
    (π : Matrix (Fin d) (Fin d) ℂ →⋆ₐ[ℂ] BoundedOperator H) (i j k l : Fin d) :
    representedMatrixUnit π (i, j) * representedMatrixUnit π (k, l) =
      if j = k then representedMatrixUnit π (i, l) else 0 := by
  by_cases h : j = k
  · subst k
    rw [if_pos rfl]
    unfold representedMatrixUnit
    rw [← map_mul, Matrix.single_mul_single_same, one_mul]
  · rw [if_neg h]
    unfold representedMatrixUnit
    rw [← map_mul, Matrix.single_mul_single_of_ne (1 : ℂ) i j k h (1 : ℂ), map_zero]

private theorem representedMatrixDualAverage_commutes_unit
    (π : Matrix (Fin d) (Fin d) ℂ →⋆ₐ[ℂ] BoundedOperator H)
    (B : BoundedOperator H) (i j : Fin d) :
    Commute (representedMatrixUnit π (i, j))
      (traceFiniteMatrixDualAverage d (representedMatrixUnit π) B) := by
  let E (r s : Fin d) := representedMatrixUnit π (r, s)
  have hLeft (r s : Fin d) :
      E i j * (E s r * B * E r s) = if j = s then E i r * B * E r s else 0 := by
    calc
      _ = (E i j * E s r) * B * E r s := by simp only [mul_assoc]
      _ = _ := by
        rw [show E i j * E s r = (if j = s then E i r else 0) from
          representedMatrixUnit_mul π i j s r]
        by_cases h : j = s <;> simp [h]
  have hRight (r s : Fin d) :
      (E s r * B * E r s) * E i j = if s = i then E s r * B * E r j else 0 := by
    rw [mul_assoc (E s r * B), show E r s * E i j = (if s = i then E r j else 0) from
      representedMatrixUnit_mul π r s i j]
    by_cases h : s = i <;> simp [h]
  have hSum :
      E i j * (∑ r : Fin d, ∑ s : Fin d, E s r * B * E r s) =
        (∑ r : Fin d, ∑ s : Fin d, E s r * B * E r s) * E i j := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r _
    simp only [hLeft, hRight, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  change E i j * traceFiniteMatrixDualAverage d (representedMatrixUnit π) B =
    traceFiniteMatrixDualAverage d (representedMatrixUnit π) B * E i j
  rw [traceFiniteMatrixDualAverage, mul_smul_comm, smul_mul_assoc]
  apply congrArg (fun T : BoundedOperator H => ((d : ℂ)⁻¹) • T)
  rw [Fintype.sum_prod_type]
  simp only [representedMatrixUnit_star]
  exact hSum

/-- The dual of the finite matrix average takes values in the commutant
of the represented matrix algebra. -/
theorem representedMatrixDualAverage_commutes
    (π : Matrix (Fin d) (Fin d) ℂ →⋆ₐ[ℂ] BoundedOperator H)
    (B : BoundedOperator H) (M : Matrix (Fin d) (Fin d) ℂ) :
    Commute (π M) (traceFiniteMatrixDualAverage d (representedMatrixUnit π) B) := by
  let D := traceFiniteMatrixDualAverage d (representedMatrixUnit π) B
  change Commute (π M) D
  refine Matrix.induction_on' M ?_ ?_ ?_
  · change π 0 * D = D * π 0
    rw [map_zero, zero_mul, mul_zero]
  · intro A C hA hC
    change π (A + C) * D = D * π (A + C)
    rw [map_add, add_mul, mul_add, hA.eq, hC.eq]
  · intro i j z
    have h : Matrix.single i j z = z • Matrix.single i j (1 : ℂ) := by
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    rw [h, map_smul]
    exact (representedMatrixDualAverage_commutes_unit π B i j).smul_left z

/-- Conjugating the input by a unitary from the stage leaves its average
unchanged. -/
theorem representedMatrixAverage_conjugate_eq
    (π : Matrix (Fin d) (Fin d) ℂ →⋆ₐ[ℂ] BoundedOperator H)
    (U : unitary (Matrix (Fin d) (Fin d) ℂ)) (T : Schatten1 H) :
    representedMatrixAverage π (traceSandwich (π (U : Matrix (Fin d) (Fin d) ℂ))
        (star (π (U : Matrix (Fin d) (Fin d) ℂ))) T) = representedMatrixAverage π T := by
  let V := π (U : Matrix (Fin d) (Fin d) ℂ)
  let A := representedMatrixUnit π
  let P := (palmer_theorem_9_1_39 H).pairing
  have hV : star V * V = 1 := by
    change star (π (U : Matrix (Fin d) (Fin d) ℂ)) * π (U : Matrix (Fin d) (Fin d) ℂ) = 1
    rw [← map_star, ← map_mul, Unitary.coe_star_mul_self, map_one]
  have hConjugate (B : BoundedOperator H) :
      star V * traceFiniteMatrixDualAverage d A B * V =
        traceFiniteMatrixDualAverage d A B := by
    let D := traceFiniteMatrixDualAverage d A B
    have hComm : Commute V D := representedMatrixDualAverage_commutes π B _
    change star V * D * V = D
    rw [mul_assoc, ← hComm.eq, ← mul_assoc, hV, one_mul]
  let T₁ := traceFiniteMatrixAverage d A (traceSandwich V (star V) T)
  let T₂ := traceFiniteMatrixAverage d A T
  have hEval (B : BoundedOperator H) : P B T₁ = P B T₂ := by
    simp only [P, T₁, T₂, (palmer_theorem_9_1_39 H).pairing_eq,
      trace_pair_finiteMatrixAverage, trace_pair_sandwich, hConjugate]
  have hNorm : ‖T₁ - T₂‖ ≤ 0 := by
    refine NormedSpace.norm_le_dual_bound ℂ _ (le_rfl : (0 : ℝ) ≤ 0) ?_
    intro f
    obtain ⟨B, rfl⟩ := (palmer_theorem_9_1_39 H).pairing_surjective f
    rw [map_sub, hEval, sub_self, norm_zero, zero_mul]
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hNorm (norm_nonneg _)))

/-- The average of represented matrix units is a contraction in trace norm. -/
theorem norm_representedMatrixAverage_le (hd : d ≠ 0)
    (π : Matrix (Fin d) (Fin d) ℂ →⋆ₐ[ℂ] BoundedOperator H) (T : Schatten1 H) :
    ‖representedMatrixAverage π T‖ ≤ ‖T‖ :=
  norm_traceFiniteMatrixAverage_le hd _ (representedMatrixUnit_normalization π) T

end Papers.DixmierSpectra260926319v2.Certificate
