module
public import Papers.PedersenFellMooreRanks.Helpers.RealizationRepresentations
public import Papers.PedersenFellMooreRanks.Helpers.SemidirectConvergence
public import Papers.PedersenFellMooreRanks.T2
public import Papers.PedersenFellMooreRanks.Helpers.FirstFamilyPedersenRanks
public import Papers.PedersenFellMooreRanks.Helpers.FirstFamilyOrbitDimensions
public import Papers.PedersenFellMooreRanks.Helpers.FirstFamilyGeometry
public import Papers.PedersenFellMooreRanks.Helpers.FirstFamilyZeroOrbit
public import Papers.PedersenFellMooreRanks.Helpers.TrivialCharacterFiber

/-!
# firstFamily_pedersenRank
-/

public section

universe u

namespace Papers.PedersenFellMooreRanks


open Ordinal
-- @env: S5
-- @node: prop:proposition-4
/-- Suppose [0 < m < k](hyp:h), [p is prime](hyp:hp), [p is congruent to one modulo
k](hyp:hpk), and [the invertible residue r modulo p has order k](hyp:hr). Under
[the integer-representative phase convention for the chosen prime](hyp:hpin21),
[discreteness of the finite acting group, continuity of its action, and the product
topology for the first-family semidirect product](hyp:hpin18),
[the characterization of character stabilizers as the elements fixing the
character](hyp:hpin19), [the integer-representative phase identity](hyp:hpin20), and
[the equivalence of character cluster points with subsequence limits](hyp:hpin15),
[the first-family group has Pedersen rank ω · m + k](goal). -/
theorem firstFamily_pedersenRank (m k : ℕ) (h : Assumptions.first_family_parameters m k)
  (p : ℕ) (hp : p.Prime) (hpk : Nat.ModEq k p 1)
  (r : (ZMod p)ˣ) (hr : orderOf r = k)
    (hpin21 : Assumptions.pin_21 (firstFamilyPrime m k h p hp hpk r hr) (firstFamilyPrimeFact m k
      h p hp hpk r hr).out.pos)
    (hpin18 : Assumptions.pin_18 _ _ (firstFamilyGroupAction m k h p hp hpk r hr))
    (hpin19 : Assumptions.pin_19 _ _ (firstFamilyGroupAction m k h p hp hpk r hr))
    (hpin20 : Assumptions.pin_20 (firstFamilyPrime m k h p hp hpk r hr) (firstFamilyPrimeFact m k
      h p hp hpk r hr).out.pos)
    (hpin15 : Assumptions.pin_15 _ _ (firstFamilyGroupAction m k h p hp hpk r hr)):
    groupPedersenRank (firstFamilyGroup m k h p hp hpk r hr) = omega0 * m + k := by
  exact firstFamilyPedersenRank m k h p hp hpk r hr


end Papers.PedersenFellMooreRanks


