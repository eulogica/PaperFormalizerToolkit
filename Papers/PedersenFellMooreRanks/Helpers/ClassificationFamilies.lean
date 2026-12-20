module
public import Papers.PedersenFellMooreRanks.Helpers.ClassificationProducts
public import Papers.PedersenFellMooreRanks.Helpers.FirstFamilyPedersenRanks
public import Papers.PedersenFellMooreRanks.Helpers.SecondFamilyPedersenRanks
public import Papers.PedersenFellMooreRanks.Helpers.SecondFamilyCStarQuotient
public import Papers.PedersenFellMooreRanks.Helpers.ReadingProofs
public import Papers.PedersenFellMooreRanks.T12

/-! # The actual family witnesses for the complete realization table
-/

@[expose] public section
noncomputable section

namespace Papers.PedersenFellMooreRanks
open Ordinal Set

/-- If [m is a positive integer](hyp:hm) and [k is an integer greater than m](hyp:hmk),
[the Fell and Pedersen rank pair (ω · m + 1, ω · m + k) is realized by a second countable
locally compact Hausdorff Moore group that is a finite product of the paper's realization
groups](goal). -/
lemma firstFamily_rankPairRealizableByProducts (m k : ℕ) (hm : 0 < m) (hmk : m < k) :
    RankPairRealizableByProducts (omega0 * (m : Ordinal.{1}) + 1)
      (omega0 * (m : Ordinal.{1}) + (k : Ordinal.{1})) := by
  let h : Assumptions.first_family_parameters m k := ⟨hm, hmk⟩
  obtain ⟨p, r, hp, hpk, hr⟩ := familyPrimeRoot_exists k (by omega)
  let G := firstFamilyGroup m k h p hp hpk r hr
  have hMoore : IsMooreGroup G :=
    semidirectGroup_moore _ _ (firstFamilyGroupAction m k h p hp hpk r hr)
  let hA := groupPin26_of_moore G inferInstance hMoore
  refine ⟨G, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hMoore, hA, ?_, ?_, firstFamily_isFiniteRealizationProduct m k h p hp hpk r hr⟩
  · exact firstFamily_fellRank m k h p hp hpk r hr
      (pin_21_holds _ _) (pin_18_holds _ _ _) (pin_19_holds _ _ _)
      (pin_20_holds _ _) (pin_15_holds _ _ _)
  · exact firstFamilyPedersenRank m k h p hp hpk r hr

/-- If [m is positive](hyp:h), [k is prime](hyp:hk) and [greater than m](hyp:hmk),
[p is prime](hyp:hp), [p is congruent to 1 modulo k](hyp:hpk), [the unit r modulo p has
order k](hyp:hr), and [the group C-star algebra of the resulting second-family group is
separable and Type I](hyp:hA), [that group's Fell rank is ω · m + 1](goal). -/
lemma secondFamilyFellRank_eq
    (m : ℕ) (h : Assumptions.second_family_parameter m)
    (k : ℕ) (hk : k.Prime) (hmk : m < k)
    (p : ℕ) (hp : p.Prime) (hpk : Nat.ModEq k p 1)
    (r : (ZMod p)ˣ) (hr : orderOf r = k)
    (hA : Assumptions.pin_26 (GroupAlgebra (secondFamilyGroup m h k hk hmk p hp hpk r hr))) :
    groupFellRank (secondFamilyGroup m h k hk hmk p hp hpk r hr) hA =
      ((omega0 * (m : Ordinal.{1}) + 1 : Ordinal.{1}) : WithTop Ordinal.{1}) := by
  let H := firstFamilyGroup m k (secondFamilyParameterProof m k h hk hmk) p hp hpk r hr
  have hMooreH : IsMooreGroup H := semidirectGroup_moore _ _
    (firstFamilyGroupAction m k (secondFamilyParameterProof m k h hk hmk) p hp hpk r hr)
  let hB := groupPin26_of_moore H inferInstance hMooreH
  apply le_antisymm (secondFamilyFellRank_le m h k hk hmk p hp hpk r hr hA)
  have hFirst := firstFamily_fellRank m k (secondFamilyParameterProof m k h hk hmk)
    p hp hpk r hr (pin_21_holds _ _) (pin_18_holds _ _ _) (pin_19_holds _ _ _)
    (pin_20_holds _ _) (pin_15_holds _ _ _)
  exact hFirst.symm.trans_le
    (secondFamilyFellRank_ge_firstFamily m h k hk hmk p hp hpk r hr hA hB)

/-- If [m is a positive integer](hyp:hm), [the Fell and Pedersen rank pair
(ω · m + 1, ω · (m + 1) + 1) is realized by a second countable locally compact Hausdorff
Moore group that is a finite product of the paper's realization groups](goal). -/
lemma secondFamily_rankPairRealizableByProducts (m : ℕ) (hm : 0 < m) :
    RankPairRealizableByProducts (omega0 * (m : Ordinal.{1}) + 1)
      (omega0 * ((m + 1 : ℕ) : Ordinal.{1}) + 1) := by
  obtain ⟨k, hmk, hk⟩ := secondFamilyPrime_exists m
  obtain ⟨p, r, hp, hpk, hr⟩ := familyPrimeRoot_exists k hk.pos
  let h : Assumptions.second_family_parameter m := hm
  let G := secondFamilyGroup m h k hk hmk p hp hpk r hr
  have hMoore : IsMooreGroup G :=
    semidirectGroup_moore _ _ (secondFamilyGroupAction m h k hk hmk p hp hpk r hr)
  let hA := groupPin26_of_moore G inferInstance hMoore
  refine ⟨G, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hMoore, hA, ?_, ?_,
    secondFamily_isFiniteRealizationProduct m h k hk hmk p hp hpk r hr⟩
  · exact secondFamilyFellRank_eq m h k hk hmk p hp hpk r hr hA
  · exact secondFamilyPedersenRank m h k hk hmk p hp hpk r hr

end Papers.PedersenFellMooreRanks
