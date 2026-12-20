module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Dyadic reduction of the integer special linear group

The reduction kernels of `SL₃(ℤ)` have finite index and intersect trivially.
The entrywise proof uses a dyadic modulus larger than the absolute value
of each particular difference of entries.
-/

@[expose] public section

namespace Papers.DixmierSpectra260926319v2.Certificate

/-- The integer special linear group used in the crossed-product example. -/
abbrev SL3Integer := Matrix.SpecialLinearGroup (Fin 3) ℤ

/-- The target of reduction modulo `2 ^ n`. -/
abbrev SL3DyadicFactor (n : ℕ) := Matrix.SpecialLinearGroup (Fin 3) (ZMod (2 ^ n))

/-- Reduction of each integer matrix entry modulo `2 ^ n`. -/
def sl3DyadicReduce (n : ℕ) : SL3Integer →* SL3DyadicFactor n :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (2 ^ n)))

/-- The dyadic congruence subgroup at level `n`. -/
def sl3DyadicCongruenceKernel (n : ℕ) : Subgroup SL3Integer := (sl3DyadicReduce n).ker

theorem finite_sl3DyadicFactor (n : ℕ) : Finite (SL3DyadicFactor n) := by
  letI : NeZero (2 ^ n : ℕ) := ⟨pow_ne_zero n (by decide : (2 : ℕ) ≠ 0)⟩
  infer_instance

theorem sl3DyadicCongruenceKernel_normal (n : ℕ) : (sl3DyadicCongruenceKernel n).Normal := by
  change (sl3DyadicReduce n).ker.Normal
  infer_instance

theorem sl3DyadicCongruenceKernel_finiteIndex (n : ℕ) :
    (sl3DyadicCongruenceKernel n).FiniteIndex := by
  letI : Finite (SL3DyadicFactor n) := finite_sl3DyadicFactor n
  exact Subgroup.finiteIndex_ker (sl3DyadicReduce n)

/-- The simultaneous homomorphism given by all dyadic reductions. -/
def sl3DyadicDiagonal : SL3Integer →* (∀ n : ℕ, SL3DyadicFactor n) where
  toFun A n := sl3DyadicReduce n A
  map_one' := funext fun n ↦ (sl3DyadicReduce n).map_one
  map_mul' A B := funext fun n ↦ (sl3DyadicReduce n).map_mul A B

private theorem int_eq_zero_of_all_dyadic_cast_zero (a : ℤ)
    (h : ∀ n : ℕ, (a : ZMod (2 ^ n)) = 0) : a = 0 := by
  have hdvd : (2 ^ a.natAbs : ℕ) ∣ a.natAbs :=
    Int.natCast_dvd.mp <| (ZMod.intCast_zmod_eq_zero_iff_dvd a _).mp (h a.natAbs)
  have hlt : a.natAbs < (2 : ℕ) ^ a.natAbs := Nat.lt_pow_self (by decide)
  exact Int.natAbs_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt hdvd hlt)

/-- Dyadic reduction distinguishes different determinant-one integer matrices. -/
theorem sl3DyadicDiagonal_injective : Function.Injective sl3DyadicDiagonal := by
  intro A B h
  apply Matrix.SpecialLinearGroup.ext A B
  intro i j
  apply sub_eq_zero.mp
  apply int_eq_zero_of_all_dyadic_cast_zero
  intro n
  have hEntry := congrArg (fun C : SL3DyadicFactor n ↦ C i j) (congrFun h n)
  change (A i j : ZMod (2 ^ n)) = (B i j : ZMod (2 ^ n)) at hEntry
  rw [Int.cast_sub, hEntry, sub_self]

theorem sl3DyadicReduce_eq_one_iff (A : SL3Integer) :
    (∀ n, sl3DyadicReduce n A = 1) ↔ A = 1 := by
  constructor
  · intro h
    apply sl3DyadicDiagonal_injective
    funext n
    exact (h n).trans (sl3DyadicReduce n).map_one.symm
  · rintro rfl n
    exact (sl3DyadicReduce n).map_one

/-- The dyadic congruence filtration has trivial kernel intersection. -/
theorem iInf_sl3DyadicCongruenceKernel_eq_bot :
    (⨅ n, sl3DyadicCongruenceKernel n) = ⊥ := by
  apply Subgroup.ext
  intro A
  simpa only [Subgroup.mem_iInf, sl3DyadicCongruenceKernel, MonoidHom.mem_ker, Subgroup.mem_bot]
    using sl3DyadicReduce_eq_one_iff A

end Papers.DixmierSpectra260926319v2.Certificate
