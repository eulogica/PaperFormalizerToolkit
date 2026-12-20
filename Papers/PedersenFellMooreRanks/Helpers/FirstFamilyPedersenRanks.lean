module
public import Papers.PedersenFellMooreRanks.Helpers.FirstFamilyFiltration
public import Papers.PedersenFellMooreRanks.Helpers.FirstFamilyZeroOrbitMaximum
public import Papers.PedersenFellMooreRanks.Helpers.FiniteFiltrationRanks

/-! # The first-family Pedersen rank and length

Paper-owned proof helpers for the first-family Pedersen rank. No literature axiom is introduced.
-/

@[expose] public section

namespace Papers.PedersenFellMooreRanks
open Ordinal Set
variable (m k : ℕ) (h : Assumptions.first_family_parameters m k)
  (p : ℕ) (hp : p.Prime) (hpk : Nat.ModEq k p 1)
  (r : (ZMod p)ˣ) (hr : orderOf r = k)
local notation "FF" => FirstFamilyFiniteGroup m k h p hp hpk r hr
local notation "GA" => firstFamilyGroupAction m k h p hp hpk r hr
local notation "GG" => firstFamilyGroup m k h p hp hpk r hr

/-- With 0 < m < k, p prime, p congruent to one modulo k,
and r of multiplicative order k, [the Pedersen rank of the first-family group is
omega times m plus k](goal), where omega is the first infinite ordinal and the operations
are ordinal multiplication and addition. -/
lemma firstFamilyPedersenRank : groupPedersenRank GG = omega0 * m + k := by
  have hd := firstFamilyWeightFiltration_derivative m k h p hp hpk r hr
  have hempty : weightDerivative (groupNaturalWeight GG) ((m+1 : ℕ) : Ordinal.{1}) = ∅ :=
    (hd (m+1) (le_refl _)).trans (firstFamilyWeightFiltration_empty m k h p hp hpk r hr)
  change spaceRank (groupNaturalWeight GG) = _
  apply spaceRank_eq_of_last_finite_order _ m k
  · exact pointOrder_le_of_empty_finite_derivative _ m hempty
  · intro q hq
    exact (firstFamily_zeroFiber_iff_weight_le m k h p hp hpk r hr q).mp
      ((firstFamilyWeightFiltration_last_pointOrder_iff m k h p hp hpk r hr q).mp hq)
  · obtain ⟨q, hq, hw⟩ := firstFamily_zeroFiber_maximum_attained m k h p hp hpk r hr
    exact ⟨q, (firstFamilyWeightFiltration_last_pointOrder_iff m k h p hp hpk r hr q).mpr hq, hw⟩

-- keep: Preserve the verified public firstFamilyPedersenLength interface in FirstFamilyPedersenRanks from the existing proof snapshot. It currently has no caller in this run; keeping its exact statement and proof maintains the reusable compatibility API requested for this formalization.
/-- With 0 < m < k, p prime, p congruent to one modulo k,
and r of multiplicative order k, [the Pedersen length of the first-family group
is the finite ordinal m + 1](goal). -/
lemma firstFamilyPedersenLength : groupPedersenLength GG = (m+1 : ℕ) := by
  have hd := firstFamilyWeightFiltration_derivative m k h p hp hpk r hr
  apply spaceOrder_eq_of_last_nonempty_finite_derivative _ m
  · exact (hd (m+1) (le_refl _)).trans (firstFamilyWeightFiltration_empty m k h p hp hpk r hr)
  · obtain ⟨q, hq, hw⟩ := firstFamily_zeroFiber_maximum_attained m k h p hp hpk r hr
    rw [hd m (by omega), firstFamilyWeightFiltration_last]
    exact ⟨q, hq⟩

end Papers.PedersenFellMooreRanks
