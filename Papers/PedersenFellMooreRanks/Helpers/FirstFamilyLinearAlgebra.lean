module
public import Papers.PedersenFellMooreRanks.Helpers.Stabilizers
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Dual.Lemmas
/-! # The first-family lambda functionals span the full dual

The coordinate roots are distinct and different from one. Vandermonde inversion on
the first m lambda rows proves their common kernel zero; finite-dimensional duality
then gives the full-dual span assertion. This is the polynomial-root argument in matrix form.
-/
@[expose] public section
namespace Papers.PedersenFellMooreRanks
open Set
variable (m k : ℕ) (h : Assumptions.first_family_parameters m k)
  (p : ℕ) (hp : p.Prime) (hpk : Nat.ModEq k p 1)
  (r : (ZMod p)ˣ) (hr : orderOf r = k)
local notation "P" => firstFamilyPrime m k h p hp hpk r hr
local notation "N" => FirstFamilyVectorGroup m k h p hp hpk r hr
local notation "R" => firstFamilyRoot m k h p hp hpk r hr
local notation "v" => firstFamilyV m k h p hp hpk r hr
local notation "lam" => firstFamilyLambda m k h p hp hpk r hr

/-- For [a nonnegative index j](hyp:j) and [a finite-field vector n](hyp:n),
[the functional v at j evaluates on n
as the sum, over coordinates i from zero to m minus one, of coordinate i of n multiplied
by the j-th power of the root r raised to i + 1](goal). -/
lemma firstFamilyV_nat_apply (j : ℕ) (n : N) :
    v (j : ℤ) n = ∑ i : Fin m, ((R : ZMod P)^(i.1+1))^j * n i := by
  simp only [firstFamilyV, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
    smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  have he : ((i.1+1 : ℕ) * (j : ℤ) : ℤ) = (((i.1+1)*j : ℕ) : ℤ) := by push_cast; rfl
  rw [he, zpow_natCast, Units.val_pow_eq_pow_val, pow_mul]

/-- For [a nonnegative index j](hyp:j) and [a finite-field vector n](hyp:n),
[the lambda functional at j evaluates
on n as the sum, over coordinates i from zero to m minus one, of one minus the coordinate
root r raised to i + 1, times coordinate i of n, times the j-th power of that root](goal). -/
lemma firstFamilyLambda_nat_apply (j : ℕ) (n : N) :
    lam (j : ℤ) n = ∑ i : Fin m,
      ((1-(R : ZMod P)^(i.1+1))*n i) * ((R : ZMod P)^(i.1+1))^j := by
  change v (j : ℤ) n - v ((j+1 : ℕ) : ℤ) n = _
  rw [firstFamilyV_nat_apply, firstFamilyV_nat_apply, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ]
  ring

/-- [The first m positive powers of r are pairwise distinct
as elements of the field modulo p](goal). -/
lemma firstFamilyCoordinateRoots_injective :
    Function.Injective (fun i : Fin m ↦ (R : ZMod P)^(i.1+1)) := by
  have hmk : m < k := h.2
  intro i j hij
  have hu : R^(i.1+1) = R^(j.1+1) := by
    apply Units.ext
    simpa only [Units.val_pow_eq_pow_val] using hij
  have hi : i.1+1 < orderOf R := by change i.1+1 < orderOf r; rw [hr]; omega
  have hj : j.1+1 < orderOf R := by change j.1+1 < orderOf r; rw [hr]; omega
  have he := pow_injOn_Iio_orderOf hi hj hu
  apply Fin.ext
  omega

/-- For [a coordinate index i between zero and m minus one](hyp:i),
[the power of r with exponent i + 1 differs from one in the field modulo p](goal). -/
lemma firstFamilyCoordinateRoot_ne_one (i : Fin m) : (R : ZMod P)^(i.1+1) ≠ 1 := by
  have hmk : m < k := h.2
  intro hi
  have hu : R^(i.1+1) = 1 := by
    apply Units.ext
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using hi
  have hd := orderOf_dvd_iff_pow_eq_one.mpr hu
  change orderOf r ∣ i.1+1 at hd
  rw [hr] at hd
  have hle := Nat.le_of_dvd (Nat.succ_pos i.1) hd
  omega

/-- For [a finite-field vector n](hyp:n), if [all k lambda functionals vanish on n](hyp:hn), then
[n is the zero vector](goal). -/
lemma firstFamilyLambda_common_kernel (n : N)
    (hn : ∀ j : Fin k, lam (j.1 : ℤ) n = 0) : n = 0 := by
  classical
  have hmk : m < k := h.2
  let f : Fin m → ZMod P := fun i ↦ (R : ZMod P)^(i.1+1)
  let a : Fin m → ZMod P := fun i ↦ (1-f i)*n i
  have ha : a = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero
      (firstFamilyCoordinateRoots_injective m k h p hp hpk r hr)
    intro j
    have hj := hn ⟨j.1, by omega⟩
    rw [firstFamilyLambda_nat_apply] at hj
    exact hj
  funext i
  have hi := congrFun ha i
  change (1-f i)*n i = 0 at hi
  exact (mul_eq_zero.mp hi).resolve_left
    (sub_ne_zero.mpr (firstFamilyCoordinateRoot_ne_one m k h p hp hpk r hr i).symm)




-- @node: helper:first-family-lambda-span
/-- [The k lambda functionals span the entire linear dual
of the first-family vector space over the field modulo p](goal). -/
lemma firstFamilyLambda_span :
    Submodule.span (ZMod P) (Set.range (fun j : Fin k ↦ lam (j.1 : ℤ))) = ⊤ := by
  let S := Submodule.span (ZMod P) (Set.range (fun j : Fin k ↦ lam (j.1 : ℤ)))
  have hbot : S.dualCoannihilator = ⊥ := by
    apply le_antisymm
    · intro n hn
      change n = 0
      apply firstFamilyLambda_common_kernel m k h p hp hpk r hr
      intro j
      exact (Submodule.mem_dualCoannihilator n).mp hn _ (Submodule.subset_span ⟨j, rfl⟩)
    · exact bot_le
  have hs := Subspace.dualCoannihilator_dualAnnihilator_eq (W := S)
  rw [hbot, Submodule.dualAnnihilator_bot] at hs
  exact hs.symm

end Papers.PedersenFellMooreRanks


