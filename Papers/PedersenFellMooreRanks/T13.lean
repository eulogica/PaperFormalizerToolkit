module
public import Papers.PedersenFellMooreRanks.Helpers.SecondFamily
public import Papers.PedersenFellMooreRanks.T12
public import Papers.PedersenFellMooreRanks.T10
public import Papers.PedersenFellMooreRanks.Helpers.SecondFamilyPedersenRanks
public import Papers.PedersenFellMooreRanks.Helpers.SecondFamilyCStarQuotient

/-!
# Ranks of the extended realization family
-/

public section

universe u

namespace Papers.PedersenFellMooreRanks


open Ordinal
-- @env: S5
-- @node: prop:proposition-6
/-- Suppose [m is positive](hyp:h), [k is prime](hyp:hk), [m < k](hyp:hmk),
[p is prime](hyp:hp), [p is congruent to one modulo k](hyp:hpk), and
[the invertible residue r modulo p has order k](hyp:hr). Assuming
[the integer-representative phase convention for the chosen prime](hyp:hpin21),
[discreteness of the finite acting groups, continuity of their actions, and product
topologies for both family semidirect products](hyp:hpin18),
[the characterization of character stabilizers by fixed characters in both
families](hyp:hpin19), [the integer-representative phase identity](hyp:hpin20), and
[the equivalence of character cluster points with subsequence limits in both
families](hyp:hpin15), [the second-family group has Pedersen rank ω · (m + 1) + 1
and Fell rank ω · m + 1](goal). -/
theorem secondFamily_ranks (m : ℕ) (h : Assumptions.second_family_parameter m)
    (k : ℕ) (hk : k.Prime) (hmk : m < k)
  (p : ℕ) (hp : p.Prime) (hpk : Nat.ModEq k p 1)
  (r : (ZMod p)ˣ) (hr : orderOf r = k)
    (hpin21 : Assumptions.pin_21
      (firstFamilyPrime m k (secondFamilyParameterProof m k h hk hmk) p hp hpk r hr)
      (firstFamilyPrimeFact m k (secondFamilyParameterProof m k h hk hmk) p hp hpk r hr).out.pos)
    (hpin18 : Assumptions.pin_18 _ _ (firstFamilyGroupAction m k
        (secondFamilyParameterProof m k h hk hmk) p hp hpk r hr) ∧ Assumptions.pin_18 _ _
          (secondFamilyGroupAction m h k hk hmk p hp hpk r hr))
    (hpin19 : Assumptions.pin_19 _ _ (firstFamilyGroupAction m k
        (secondFamilyParameterProof m k h hk hmk) p hp hpk r hr) ∧ Assumptions.pin_19 _ _
          (secondFamilyGroupAction m h k hk hmk p hp hpk r hr))
    (hpin20 : Assumptions.pin_20
      (firstFamilyPrime m k (secondFamilyParameterProof m k h hk hmk) p hp hpk r hr)
      (firstFamilyPrimeFact m k (secondFamilyParameterProof m k h hk hmk) p hp hpk r hr).out.pos)
    (hpin15 : Assumptions.pin_15 _ _ (firstFamilyGroupAction m k
        (secondFamilyParameterProof m k h hk hmk) p hp hpk r hr) ∧ Assumptions.pin_15 _ _
          (secondFamilyGroupAction m h k hk hmk p hp hpk r hr)) :
    let G := secondFamilyGroup m h k hk hmk p hp hpk r hr
    let hA := groupPin26_of_moore G inferInstance
      (semidirectGroup_moore _ _ (secondFamilyGroupAction m h k hk hmk p hp hpk r hr))
     
    groupPedersenRank G = omega0 * (m + 1 : ℕ) + 1 ∧
      groupFellRank G hA = ((omega0 * m + 1 : Ordinal.{1}) : WithTop Ordinal.{1}) := by
  let G := secondFamilyGroup m h k hk hmk p hp hpk r hr
  let H := firstFamilyGroup m k (secondFamilyParameterProof m k h hk hmk) p hp hpk r hr
  have hMooreG : IsMooreGroup G :=
    semidirectGroup_moore _ _ (secondFamilyGroupAction m h k hk hmk p hp hpk r hr)
  have hMooreH : IsMooreGroup H :=
    semidirectGroup_moore _ _
      (firstFamilyGroupAction m k (secondFamilyParameterProof m k h hk hmk) p hp hpk r hr)
  have hpin26G : Assumptions.pin_26 (GroupAlgebra G) :=
    ⟨groupAlgebra_separable G inferInstance, mooreGroup_typeI G hMooreG⟩
  have hpin26H : Assumptions.pin_26 (GroupAlgebra H) :=
    ⟨groupAlgebra_separable H inferInstance, mooreGroup_typeI H hMooreH⟩
  constructor
  · exact secondFamilyPedersenRank m h k hk hmk p hp hpk r hr
  · apply le_antisymm
    · exact secondFamilyFellRank_le m h k hk hmk p hp hpk r hr hpin26G
    · have hFirst := firstFamily_fellRank m k
        (secondFamilyParameterProof m k h hk hmk) p hp hpk r hr
        hpin21 hpin18.1 hpin19.1 hpin20 hpin15.1
      have hmono := secondFamilyFellRank_ge_firstFamily m h k hk hmk p hp hpk r hr
        hpin26G hpin26H
      exact hFirst.symm.trans_le hmono


end Papers.PedersenFellMooreRanks


