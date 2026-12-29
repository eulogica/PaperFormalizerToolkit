module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination

/-!
# The elementary matrices generate SL₃(ℤ)

A matrix in SL₃(ℤ) is reduced to the identity by elementary row operations: Euclid's algorithm in
pairs of rows makes it upper triangular with nonnegative entries on the diagonal; since the
determinant is 1, the diagonal entries are 1, and the entries above the diagonal are cleared. -/

@[expose] public section

namespace Toolkit.Foundations.Operator.PropertyT

open Matrix Matrix.SpecialLinearGroup

section RowOperations

variable {n : Type*} [Fintype n] [DecidableEq n] {H : Subgroup (SpecialLinearGroup n ℤ)}

lemma transvection_mulVec_apply {i j : n} (hij : i ≠ j) (c : ℤ) (v : n → ℤ) (k : n) :
    ((transvection hij c : SpecialLinearGroup n ℤ).1 *ᵥ v) k =
      v k + if k = i then c * v j else 0 := by
  rw [transvection_coe, add_mulVec, one_mulVec, Pi.add_apply, single_mulVec]
  congr 1
  by_cases h : k = i
  · subst h
    simp
  · simp [h]

/-- If [a subgroup contains the elementary matrix E(i, j)](hyp:h), then [it contains its integral
powers](goal). -/
lemma transvection_mem {i j : n} {hij : i ≠ j} (h : transvection hij (1 : ℤ) ∈ H) (c : ℤ) :
    transvection hij c ∈ H := by
  let f : Multiplicative ℤ →* SpecialLinearGroup n ℤ :=
    { toFun := fun a ↦ transvection hij a.toAdd
      map_one' := transvection_coeff_zero hij
      map_mul' := fun a b ↦ transvection_add hij _ _ }
  have h1 : f (Multiplicative.ofAdd c) = f (Multiplicative.ofAdd 1) ^ c := by
    rw [← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one]
  change f (Multiplicative.ofAdd c) ∈ H
  rw [h1]
  exact H.zpow_mem h c

/-- An element h of H acts on the coordinates i and j only: the other entries of all vectors are
unchanged, and vectors that are zero at i and j are fixed. -/
def ActsOnPair (H : Subgroup (SpecialLinearGroup n ℤ)) (i j : n) (h : SpecialLinearGroup n ℤ) :
    Prop :=
  h ∈ H ∧ (∀ (w : n → ℤ) (k : n), k ≠ i → k ≠ j → (h.1 *ᵥ w) k = w k) ∧
    ∀ w : n → ℤ, w i = 0 → w j = 0 → h.1 *ᵥ w = w

lemma ActsOnPair.mul {i j : n} {h g : SpecialLinearGroup n ℤ} (hh : ActsOnPair H i j h)
    (hg : ActsOnPair H i j g) : ActsOnPair H i j (h * g) := by
  refine ⟨H.mul_mem hh.1 hg.1, fun w k hi hj ↦ ?_, fun w hi hj ↦ ?_⟩
  · rw [coe_mul, ← mulVec_mulVec, hh.2.1 _ k hi hj, hg.2.1 w k hi hj]
  · rw [coe_mul, ← mulVec_mulVec, hg.2.2 w hi hj, hh.2.2 w hi hj]

lemma actsOnPair_one (i j : n) : ActsOnPair H i j 1 :=
  ⟨H.one_mem, fun w k _ _ ↦ by rw [coe_one, one_mulVec], fun w _ _ ↦ by rw [coe_one, one_mulVec]⟩

lemma actsOnPair_fst {i j : n} (hij : i ≠ j) (h : transvection hij (1 : ℤ) ∈ H) (c : ℤ) :
    ActsOnPair H i j (transvection hij c) := by
  refine ⟨transvection_mem h c, fun w k hi _ ↦ ?_, fun w _ hj ↦ ?_⟩
  · rw [transvection_mulVec_apply, if_neg hi, add_zero]
  · ext k
    rw [transvection_mulVec_apply, hj, mul_zero, ite_self, add_zero]

lemma actsOnPair_snd {i j : n} (hij : i ≠ j) (h : transvection hij.symm (1 : ℤ) ∈ H) (c : ℤ) :
    ActsOnPair H i j (transvection hij.symm c) := by
  refine ⟨transvection_mem h c, fun w k _ hj ↦ ?_, fun w hi _ ↦ ?_⟩
  · rw [transvection_mulVec_apply, if_neg hj, add_zero]
  · ext k
    rw [transvection_mulVec_apply, hi, mul_zero, ite_self, add_zero]

/-- **Euclid's algorithm in two rows**: if [a subgroup contains E(i, j) and E(j, i)](hyp:h1,h2),
then [for every vector v there is an h in the subgroup, acting on the coordinates i and j only, such
that h v has the entry 0 at j and a nonnegative entry at i](goal). -/
lemma exists_reduce {i j : n} (hij : i ≠ j) (h1 : transvection hij (1 : ℤ) ∈ H)
    (h2 : transvection hij.symm (1 : ℤ) ∈ H) (v : n → ℤ) :
    ∃ h, ActsOnPair H i j h ∧ (h.1 *ᵥ v) j = 0 ∧ 0 ≤ (h.1 *ᵥ v) i := by
  have key : ∀ (v : n → ℤ) (g : SpecialLinearGroup n ℤ), ActsOnPair H i j g →
      (∃ h, ActsOnPair H i j h ∧ (h.1 *ᵥ (g.1 *ᵥ v)) j = 0 ∧ 0 ≤ (h.1 *ᵥ (g.1 *ᵥ v)) i) →
      ∃ h, ActsOnPair H i j h ∧ (h.1 *ᵥ v) j = 0 ∧ 0 ≤ (h.1 *ᵥ v) i := by
    rintro v g hg ⟨h, hh, h3, h4⟩
    refine ⟨h * g, hh.mul hg, ?_, ?_⟩ <;> rwa [coe_mul, ← mulVec_mulVec]
  induction hm : (v j).natAbs using Nat.strong_induction_on generalizing v with
  | _ m ih =>
    subst hm
    by_cases hj : v j = 0
    · by_cases hi : 0 ≤ v i
      · exact ⟨1, actsOnPair_one i j, by rwa [coe_one, one_mulVec], by rwa [coe_one, one_mulVec]⟩
      · -- Change the sign of the entry at i in three steps.
        refine key v _ (actsOnPair_snd hij h2 1) (key _ _ (actsOnPair_fst hij h1 (-2))
          (key _ _ (actsOnPair_snd hij h2 1) ⟨1, actsOnPair_one i j, ?_, ?_⟩))
        · simp only [coe_one, one_mulVec, transvection_mulVec_apply, hij, hij.symm, if_true,
            if_false, hj]
          ring
        · simp only [coe_one, one_mulVec, transvection_mulVec_apply, hij, if_true, if_false, hj]
          linarith
    · -- Divide the entry at i by the entry at j and exchange them up to sign.
      refine key v _ (actsOnPair_fst hij h1 (-(v i / v j))) ?_
      set u := (transvection hij (-(v i / v j)) : SpecialLinearGroup n ℤ).1 *ᵥ v with hu
      have hui : u i = v i % v j := by
        rw [hu, transvection_mulVec_apply, if_pos rfl, Int.emod_def]
        ring
      refine key u _ (actsOnPair_snd hij h2 (-1)) (key _ _ (actsOnPair_fst hij h1 1)
        (key _ _ (actsOnPair_snd hij h2 (-1)) (ih (u i).natAbs ?_ _ ?_)))
      · rw [hui]
        have h3 := Int.emod_nonneg (v i) hj
        have h4 := Int.emod_lt_abs (v i) hj
        rw [Int.abs_eq_natAbs] at h4
        omega
      · rw [← Int.natAbs_neg]
        congr 1
        simp only [transvection_mulVec_apply, hij, hij.symm, if_true, if_false]
        ring

end RowOperations

/-- [An upper triangular matrix with diagonal entries 1 is a product of elementary matrices](goal).
-/
lemma eq_mul_transvection (C : SpecialLinearGroup (Fin 3) ℤ) (d00 : C.1 0 0 = 1) (c10 : C.1 1 0 = 0)
    (c20 : C.1 2 0 = 0) (d11 : C.1 1 1 = 1) (c21 : C.1 2 1 = 0) (d22 : C.1 2 2 = 1) :
    C = transvection (show (0 : Fin 3) ≠ 2 by decide) (C.1 0 2 - C.1 0 1 * C.1 1 2) *
      (transvection (show (0 : Fin 3) ≠ 1 by decide) (C.1 0 1) *
        transvection (show (1 : Fin 3) ≠ 2 by decide) (C.1 1 2)) := by
  apply Subtype.ext
  ext k l
  rw [coe_mul, coe_mul, transvection_coe, transvection_coe, transvection_coe]
  fin_cases k <;> fin_cases l <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.single_apply, Matrix.one_apply, c10, c20,
      c21, d00, d11, d22]

/-- [The elementary matrices E(i, j) generate SL₃(ℤ)](goal). -/
theorem eq_top_of_transvection_mem (H : Subgroup (SpecialLinearGroup (Fin 3) ℤ))
    (h : ∀ (i j : Fin 3) (hij : i ≠ j), transvection hij (1 : ℤ) ∈ H) : H = ⊤ := by
  rw [eq_top_iff]
  rintro A -
  -- The first column becomes (d, 0, 0) with d ≥ 0.
  obtain ⟨g₁, hg₁, h1, -⟩ := exists_reduce (H := H) (i := 1) (j := 2) (by decide)
    (h _ _ _) (h _ _ _)
    (A.1 *ᵥ Pi.single 0 1)
  obtain ⟨g₂, hg₂, h2, h3⟩ := exists_reduce (H := H) (i := 0) (j := 1) (by decide)
    (h _ _ _) (h _ _ _)
    (g₁.1 *ᵥ (A.1 *ᵥ Pi.single 0 1))
  have h4 := hg₂.2.1 (g₁.1 *ᵥ (A.1 *ᵥ Pi.single 0 1)) 2 (by decide) (by decide)
  rw [h1] at h4
  -- The second column becomes (x, d', 0) with d' ≥ 0.
  obtain ⟨g₃, hg₃, h5, h6⟩ := exists_reduce (H := H) (i := 1) (j := 2) (by decide)
    (h _ _ _) (h _ _ _)
    (g₂.1 *ᵥ (g₁.1 *ᵥ (A.1 *ᵥ Pi.single 1 1)))
  have h7 := hg₃.2.2 _ h2 h4
  let C := g₃ * (g₂ * (g₁ * A))
  have hC : ∀ k l, C.1 k l =
      (g₃.1 *ᵥ (g₂.1 *ᵥ (g₁.1 *ᵥ (A.1 *ᵥ Pi.single l 1)))) k := fun k l ↦ by
    change (g₃ * (g₂ * (g₁ * A))).1 k l = _
    rw [coe_mul, coe_mul, coe_mul, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, mulVec_single_one,
      Matrix.mul_assoc, Matrix.mul_assoc]
    rfl
  have c00 : 0 ≤ C.1 0 0 := by rw [hC, h7]; exact h3
  have c10 : C.1 1 0 = 0 := by rw [hC, h7]; exact h2
  have c20 : C.1 2 0 = 0 := by rw [hC, h7]; exact h4
  have c11 : 0 ≤ C.1 1 1 := by rw [hC]; exact h6
  have c21 : C.1 2 1 = 0 := by rw [hC]; exact h5
  have hdet : C.1 0 0 * (C.1 1 1 * C.1 2 2) = 1 := by
    have h8 := C.2
    rw [det_fin_three, c10, c20, c21] at h8
    linarith
  have d00 : C.1 0 0 = 1 := by
    rcases Int.isUnit_iff.mp (IsUnit.of_mul_eq_one _ hdet) with h8 | h8 <;> omega
  rw [d00, one_mul] at hdet
  have d11 : C.1 1 1 = 1 := by
    rcases Int.isUnit_iff.mp (IsUnit.of_mul_eq_one _ hdet) with h8 | h8 <;> omega
  rw [d11, one_mul] at hdet
  -- Clear the entries above the diagonal.
  have hCH : C ∈ H := by
    have h8 := eq_mul_transvection C d00 c10 c20 d11 c21 hdet
    rw [h8]
    exact H.mul_mem (transvection_mem (h _ _ _) _)
      (H.mul_mem (transvection_mem (h _ _ _) _) (transvection_mem (h _ _ _) _))
  exact (H.mul_mem_cancel_left hg₁.1).mp ((H.mul_mem_cancel_left hg₂.1).mp
    ((H.mul_mem_cancel_left hg₃.1).mp hCH))

end Toolkit.Foundations.Operator.PropertyT
