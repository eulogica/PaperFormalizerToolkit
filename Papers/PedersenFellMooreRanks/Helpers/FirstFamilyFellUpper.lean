module
public import Papers.PedersenFellMooreRanks.Helpers.FirstFamilyPedersenRanks
public import Papers.PedersenFellMooreRanks.Helpers.FinitePedersenFellBound

/-! # FirstFamilyFellUpper

Paper-owned proof helper; no new literature axioms.
-/

@[expose] public section

namespace Papers.PedersenFellMooreRanks
open Ordinal
variable (m k : ℕ) (h : Assumptions.first_family_parameters m k)
  (p : ℕ) (hp : p.Prime) (hpk : Nat.ModEq k p 1)
  (r : (ZMod p)ˣ) (hr : orderOf r = k)
local notation "GA" => firstFamilyGroupAction m k h p hp hpk r hr
local notation "GG" => firstFamilyGroup m k h p hp hpk r hr

set_option backward.isDefEq.respectTransparency false in
/-- If m is positive and less than k, p is prime,
p is congruent to one modulo k, r has order k, and
[the first-family group algebra is separable and of type I](hyp:hA), then
[the group's Fell rank is at most the ordinal ω times m plus one](goal). -/
theorem firstFamilyFellRank_le
    (hA : Assumptions.pin_26 (GroupAlgebra GG)) :
    groupFellRank GG hA ≤ ((omega0 * m + 1 : Ordinal.{1}) : WithTop Ordinal.{1}) := by
  apply groupFellRank_le_of_pedersenRank_lt_finite_limit GG
    (semidirectGroup_moore _ _ GA) hA m
  rw [firstFamilyPedersenRank m k h p hp hpk r hr, Nat.cast_add, Nat.cast_one, mul_add_one]
  exact (add_lt_add_iff_left _).mpr (natCast_lt_omega0 k)
end Papers.PedersenFellMooreRanks


