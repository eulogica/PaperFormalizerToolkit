module
public import Papers.PedersenFellMooreRanks.Helpers.FirstFamilyFellRank
public import Papers.PedersenFellMooreRanks.Helpers.RealizationRepresentations
public import Papers.PedersenFellMooreRanks.Helpers.SemidirectConvergence
public import Papers.PedersenFellMooreRanks.T2
public import Papers.PedersenFellMooreRanks.T11
public import Papers.PedersenFellMooreRanks.Helpers.OperatorRankLowerSemicontinuity
public import Papers.PedersenFellMooreRanks.Helpers.IndependentIntertwinerEvaluation
public import Papers.PedersenFellMooreRanks.Helpers.FiniteMultiplicityRankBound

/-!
# firstFamily_fellRank
-/

public section

universe u

namespace Papers.PedersenFellMooreRanks


open Ordinal
-- @env: S5
-- @node: prop:proposition-5
/-- Suppose [0 < m < k](hyp:h), [p is prime](hyp:hp), [p is congruent to one modulo
k](hyp:hpk), and [the invertible residue r modulo p has order k](hyp:hr). Assuming
[the integer-representative phase convention for the chosen prime](hyp:hpin21),
[discreteness of the finite acting group, continuity of its action, and the product
topology for the first-family semidirect product](hyp:hpin18),
[the characterization of character stabilizers as the elements fixing the
character](hyp:hpin19), [the integer-representative phase identity](hyp:hpin20), and
[the equivalence of character cluster points with subsequence limits](hyp:hpin15),
[the first-family group has Fell rank ω · m + 1](goal). -/
theorem firstFamily_fellRank (m k : ℕ) (h : Assumptions.first_family_parameters m k)
  (p : ℕ) (hp : p.Prime) (hpk : Nat.ModEq k p 1)
  (r : (ZMod p)ˣ) (hr : orderOf r = k)
    (hpin21 : Assumptions.pin_21 (firstFamilyPrime m k h p hp hpk r hr) (firstFamilyPrimeFact m k
      h p hp hpk r hr).out.pos)
    (hpin18 : Assumptions.pin_18 _ _ (firstFamilyGroupAction m k h p hp hpk r hr))
    (hpin19 : Assumptions.pin_19 _ _ (firstFamilyGroupAction m k h p hp hpk r hr))
    (hpin20 : Assumptions.pin_20 (firstFamilyPrime m k h p hp hpk r hr) (firstFamilyPrimeFact m k
      h p hp hpk r hr).out.pos)
    (hpin15 : Assumptions.pin_15 _ _ (firstFamilyGroupAction m k h p hp hpk r hr)):
    let G := firstFamilyGroup m k h p hp hpk r hr
    let hA := groupPin26_of_moore G inferInstance
      (semidirectGroup_moore _ _ (firstFamilyGroupAction m k h p hp hpk r hr))
    groupFellRank G hA = ((omega0 * m + 1 : Ordinal.{1}) : WithTop Ordinal.{1}) := by
  exact firstFamilyFellRank m k h p hp hpk r hr _


end Papers.PedersenFellMooreRanks




