/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Units.Hom
public import Mathlib.Algebra.GroupWithZero.Hom
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Data.Nat.Cast.Basic
public import Mathlib.Data.Set.Finite.Basic
-- `Nat.card` occurs in the statement about a group with zero with two elements below.
public import Mathlib.SetTheory.Cardinal.Finite
-- Non-public: `Nat.card_units` counts the units of a group with zero, in one proof only.
import Mathlib.Algebra.GroupWithZero.Units.Fintype

/-!
# Units and powers in groups with zero

Elementary facts about a group with zero `G₀` and its units, and local ring homomorphisms.

A product `a ^ i * a⁻¹ ^ (n - i)`, in which the two exponents are natural numbers adding up to
`n`, is the integer power `a ^ (2 * i - n)`.  Such a product is what a diagonal matrix
`diag(a, a⁻¹)` contributes to a monomial of degree `n`, so the identity is the exponent
bookkeeping behind a weight computation. In the same spirit, if `a ^ (2 * r + k) = 1` then
`(a ^ (-2)) ^ r = a ^ k`, the bookkeeping behind the weight of an automorphy factor at a fixed
point.

Mathlib splits an integer power as a quotient (`zpow_sub₀`, `zpow_natCast_sub_natCast₀`) and
subtracts natural-number exponents (`pow_sub₀`, `inv_pow_sub₀`); this is the corresponding
statement for the exponents `i` and `n - i` of `a` and `a⁻¹`.

A group with zero with two elements has a trivial unit group: by `Nat.card_units` the units are
one fewer than the elements, so there is exactly one of them.  This is why a field with two
elements has no pair of distinct units, hence none of the invariants indexed by such a pair.

A local ring homomorphism reflects units, and it carries the natural number `n` to `n`; so `n` is
invertible in the source as soon as it is invertible in the target. For an algebra map of fields
`K → L` this is how invertibility of `n` travels from `L` down to `K`.

Finally, the units of an infinite group with zero are infinite: deleting zero leaves infinitely
many elements, each of which defines a unit. In particular, its unit group is nontrivial.

Mathlib's `div_mul_div_cancel₀` cancels `b` in `a / b * (b / c) = a / c` for `b ≠ 0`. The identity
also holds when `b = 0` as long as `a = 0` then, as for the elapsed time `max 0 (min t d)` of a time
interval of length `d`; this is the companion of Mathlib's `div_mul_cancel_of_imp`.

## Main results

* `TauCeti.pow_mul_inv_pow_eq_zpow₀`: `a ^ i * a⁻¹ ^ (n - i) = a ^ (2 * i - n)` for `i ≤ n`.
* `TauCeti.zpow_neg_two_pow_eq_zpow₀`: `(a ^ (-2)) ^ r = a ^ k` when `a ^ (2 * r + k) = 1`.
* `TauCeti.subsingleton_units_of_natCard_eq_two`: a group with zero with two elements has a
  trivial unit group.
* `TauCeti.isUnit_natCast_of_isUnit_natCast`: a natural number invertible in the target of a
  local ring homomorphism is invertible in its source.
* `TauCeti.instInfiniteUnitsOfInfiniteGroupWithZero`: the units of an infinite group with zero
  are infinite.
* `TauCeti.div_mul_div_cancel_of_imp`: `a / b * (b / c) = a / c` when `b = 0` forces `a = 0`.
-/

public section

namespace TauCeti

/-- The units of an infinite group with zero form an infinite group. -/
instance instInfiniteUnitsOfInfiniteGroupWithZero {G₀ : Type*} [GroupWithZero G₀] [Infinite G₀] :
    Infinite G₀ˣ := by
  have : Infinite {x : G₀ // x ≠ 0} :=
    (Set.finite_singleton (0 : G₀)).infinite_compl.to_subtype
  exact unitsEquivNeZero.infinite_iff.mpr this

/-- If [a is nonzero](hyp:ha) and [i is at most n](hyp:hi), then [the i-th power of a
times the (n minus i)-th power of its inverse equals a raised to the integer exponent
twice i minus n](goal). -/
theorem pow_mul_inv_pow_eq_zpow₀ {G₀ : Type*} [GroupWithZero G₀] {a : G₀} (ha : a ≠ 0) {i n : ℕ}
    (hi : i ≤ n) : a ^ i * a⁻¹ ^ (n - i) = a ^ (2 * (i : ℤ) - n) := by
  -- the exponent `2 * i - n` is the exponent of `a` minus the exponent of `a⁻¹`
  have hexp : 2 * (i : ℤ) - n = (i : ℤ) - ((n - i : ℕ) : ℤ) := by omega
  rw [hexp, zpow_sub₀ ha, zpow_natCast, zpow_natCast, inv_pow, div_eq_mul_inv]

-- keep: Preserve zpow_neg_two_pow_eq_zpow₀ as public API of the recorded TauCeti proof-source snapshot; it is deliberately retained with its provenance and license even though this run has no current caller.
/-- If [a raised to twice r plus k is the identity](hyp:h), then [the r-th power of a
raised to minus two equals a raised to k](goal). -/
theorem zpow_neg_two_pow_eq_zpow₀ {G₀ : Type*} [GroupWithZero G₀] {a : G₀} {r : ℕ}
    {k : ℤ} (h : a ^ (2 * r + k) = 1) : (a ^ (-2 : ℤ)) ^ r = a ^ k := by
  by_cases ha : a = 0
  · subst ha
    by_cases hk : 2 * (r : ℤ) + k = 0
    · obtain rfl : k = -2 * r := by omega
      rcases Nat.eq_zero_or_pos r with rfl | hr
      · simp
      · simp [zero_zpow, hr.ne']
    · rw [zero_zpow _ hk] at h
      exact (zero_ne_one h).elim
  rw [← zpow_natCast, ← zpow_mul, ← mul_one (a ^ ((-2 : ℤ) * r)), ← h, ← zpow_add₀ ha]
  congr 1
  omega

-- keep: Preserve subsingleton_units_of_natCard_eq_two as public API of the recorded TauCeti proof-source snapshot; it is deliberately retained with its provenance and license even though this run has no current caller.
/-- If [a group with zero has exactly two elements](hyp:h), then [any two of its invertible
elements are equal](goal). -/
theorem subsingleton_units_of_natCard_eq_two {G₀ : Type*} [GroupWithZero G₀]
    (h : Nat.card G₀ = 2) : Subsingleton G₀ˣ :=
  (Nat.card_eq_one_iff_unique.1 (by rw [Nat.card_units G₀, h])).1

-- keep: Preserve isUnit_natCast_of_isUnit_natCast as public API of the recorded TauCeti proof-source snapshot; it is deliberately retained with its provenance and license even though this run has no current caller.
/-- For a local ring homomorphism from R to S, if [the natural number n is invertible in
S](hyp:hn), then [n is invertible in R](goal). -/
theorem isUnit_natCast_of_isUnit_natCast {R S F : Type*} [Semiring R] [Semiring S] [FunLike F R S]
    [RingHomClass F R S] (f : F) [IsLocalHom f] {n : ℕ} (hn : IsUnit (n : S)) : IsUnit (n : R) :=
  IsUnit.of_map f (n : R) (by rwa [map_natCast])

-- keep: Preserve div_mul_div_cancel_of_imp as public API of the recorded TauCeti proof-source snapshot; it is deliberately retained with its provenance and license even though this run has no current caller.
/-- If [a is zero whenever b is zero](hyp:h), then [a divided by b, multiplied by b divided
by c, equals a divided by c](goal). -/
theorem div_mul_div_cancel_of_imp {G₀ : Type*} [GroupWithZero G₀] {a b c : G₀}
    (h : b = 0 → a = 0) : a / b * (b / c) = a / c := by
  rw [← mul_div_assoc, div_mul_cancel_of_imp h]

end TauCeti
