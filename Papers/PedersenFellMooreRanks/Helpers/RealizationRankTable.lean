module
public import Papers.PedersenFellMooreRanks.Helpers.ClassificationFamilies
public import Papers.PedersenFellMooreRanks.Helpers.WithDihedralFactors

/-! # The concrete finite-product rank table
These are the actual first-family/SU(2) and second-family/dihedral/SU(2) or Gamma products.
The iterated dihedral factor has a checked continuous group isomorphism to the finite Pi power.
The structural `pin_26` proof argument is always supplied by the proved Moore/domain helpers.
-/

@[expose] public section
noncomputable section

namespace Papers.PedersenFellMooreRanks
open Ordinal

-- keep: Preserve firstFamily_times_su2_ranks as an independent law or endpoint of the draft's concrete RealizationRankTable model/example certificate; the full examples and boundary checks remain in scope even when the classification uses another proved route.
/-- Suppose [0 < m < k](hyp:h), [p is prime](hyp:hp), [p is congruent to one modulo k](hyp:hpk),
and [the invertible residue r modulo p has order k](hyp:hr). If [the full group algebra of the
first-family group times SU(2) is separable and Type I](hyp:hA), [this product has Fell rank
ω·m + 1 and Pedersen rank ω·(m + 1)](goal). -/
lemma firstFamily_times_su2_ranks
    (m k : ℕ) (h : Assumptions.first_family_parameters m k)
    (p : ℕ) (hp : p.Prime) (hpk : Nat.ModEq k p 1)
    (r : (ZMod p)ˣ) (hr : orderOf r = k)
    (hA : Assumptions.pin_26
      (GroupAlgebra (firstFamilyGroup m k h p hp hpk r hr × SpecialUnitaryTwo))) :
    groupFellRank (firstFamilyGroup m k h p hp hpk r hr × SpecialUnitaryTwo) hA =
      ((omega0 * (m : Ordinal.{1}) + 1 : Ordinal.{1}) : WithTop Ordinal.{1}) ∧
    groupPedersenRank (firstFamilyGroup m k h p hp hpk r hr × SpecialUnitaryTwo) =
      omega0 * ((m + 1 : ℕ) : Ordinal.{1}) := by
  let G := firstFamilyGroup m k h p hp hpk r hr
  have hMoore : IsMooreGroup G :=
    semidirectGroup_moore _ _ (firstFamilyGroupAction m k h p hp hpk r hr)
  have hGL : Assumptions.product_f_groups G SpecialUnitaryTwo :=
    ⟨⟨inferInstance, hMoore⟩, ⟨inferInstance, compactGroup_isMoore _⟩⟩
  have hF := firstFamily_fellRank m k h p hp hpk r hr
    (pin_21_holds _ _) (pin_18_holds _ _ _) (pin_19_holds _ _ _)
    (pin_20_holds _ _) (pin_15_holds _ _ _)
  refine ⟨((fellRank_product G SpecialUnitaryTwo hGL).2 su2_fellRank).trans hF, ?_⟩
  simpa only [Nat.add_zero] using groupPedersenRank_product_unbounded_tail G SpecialUnitaryTwo
    hGL m 0 k (by have hh : 0 < m ∧ m < k := h; omega)
    (firstFamilyPedersenRank m k h p hp hpk r hr) su2_unboundedNaturalRankProfile

section SecondFamilyRows
variable (m : ℕ) (h : Assumptions.second_family_parameter m)
  (k : ℕ) (hk : k.Prime) (hmk : m < k)
  (p : ℕ) (hp : p.Prime) (hpk : Nat.ModEq k p 1)
  (r : (ZMod p)ˣ) (hr : orderOf r = k)
local notation "B" => secondFamilyGroup m h k hk hmk p hp hpk r hr
local notation "A" n => WithDihedralFactors B n

-- keep: Preserve secondFamily_dihedral_times_su2_ranks as an independent law or endpoint of the draft's concrete RealizationRankTable model/example certificate; the full examples and boundary checks remain in scope even when the classification uses another proved route.
/-- Suppose m is positive, k is prime, m < k,
p is prime, p is congruent to one modulo k, and
the invertible residue r modulo p has order k. If [the full group algebra of the
second-family group times n infinite dihedral factors and SU(2) is separable and Type I](hyp:hA),
[this product has Fell rank ω·m + 1 and Pedersen rank ω·(m + n + 2)](goal). -/
lemma secondFamily_dihedral_times_su2_ranks (n : ℕ)
    (hA : Assumptions.pin_26 (GroupAlgebra ((A n) × SpecialUnitaryTwo))) :
    groupFellRank ((A n) × SpecialUnitaryTwo) hA =
      ((omega0 * (m : Ordinal.{1}) + 1 : Ordinal.{1}) : WithTop Ordinal.{1}) ∧
    groupPedersenRank ((A n) × SpecialUnitaryTwo) =
      omega0 * ((m + n + 2 : ℕ) : Ordinal.{1}) := by
  have hMooreB : IsMooreGroup B :=
    semidirectGroup_moore _ _ (secondFamilyGroupAction m h k hk hmk p hp hpk r hr)
  let hB := groupPin26_of_moore B inferInstance hMooreB
  have hMooreA := withDihedralFactors_moore B hMooreB n
  have hGL : Assumptions.product_f_groups ((A n)) SpecialUnitaryTwo :=
    ⟨⟨inferInstance, hMooreA⟩, ⟨inferInstance, compactGroup_isMoore _⟩⟩
  have hF : groupFellRank ((A n)) (withDihedralFactorsRankDomain B hMooreB n) =
      ((omega0 * (m : Ordinal.{1}) + 1 : Ordinal.{1}) : WithTop Ordinal.{1}) :=
    (withDihedralFactors_fellRank B hMooreB hB n).trans
      (secondFamilyFellRank_eq m h k hk hmk p hp hpk r hr hB)
  have hP := withDihedralFactors_pedersenRank B hMooreB (m + 1) 1 Nat.one_pos
    (by simpa only [Nat.cast_one] using secondFamilyPedersenRank m h k hk hmk p hp hpk r hr) n
  refine ⟨((fellRank_product ((A n)) SpecialUnitaryTwo hGL).2 su2_fellRank).trans hF, ?_⟩
  have heq : m + 1 + n + 0 + 1 = m + n + 2 := by omega
  simpa only [heq] using
    groupPedersenRank_product_unbounded_tail ((A n)) SpecialUnitaryTwo hGL (m + 1 + n) 0 1
      Nat.one_pos hP su2_unboundedNaturalRankProfile

-- keep: Preserve secondFamily_dihedral_times_gamma_ranks as an independent law or endpoint of the draft's concrete RealizationRankTable model/example certificate; the full examples and boundary checks remain in scope even when the classification uses another proved route.
/-- Suppose m is positive, k is prime, m < k,
p is prime, p is congruent to one modulo k,
the invertible residue r modulo p has order k, and [l is positive](hyp:hl).
If [the full group algebra of the second-family group times n infinite dihedral factors and
the finite group Γ indexed by l is separable and Type I](hyp:hA), [this product has Fell rank
ω·m + 1 and Pedersen rank ω·(m + n + 1) + l](goal). -/
lemma secondFamily_dihedral_times_gamma_ranks (n l : ℕ) (hl : 0 < l)
    (hA : Assumptions.pin_26 (GroupAlgebra ((A n) × gammaGroup l hl))) :
    groupFellRank ((A n) × gammaGroup l hl) hA =
      ((omega0 * (m : Ordinal.{1}) + 1 : Ordinal.{1}) : WithTop Ordinal.{1}) ∧
    groupPedersenRank ((A n) × gammaGroup l hl) =
      omega0 * ((m + n + 1 : ℕ) : Ordinal.{1}) + (l : Ordinal.{1}) := by
  have hMooreB : IsMooreGroup B :=
    semidirectGroup_moore _ _ (secondFamilyGroupAction m h k hk hmk p hp hpk r hr)
  let hB := groupPin26_of_moore B inferInstance hMooreB
  have hMooreA := withDihedralFactors_moore B hMooreB n
  have hGL : Assumptions.product_f_groups ((A n)) (gammaGroup l hl) :=
    ⟨⟨inferInstance, hMooreA⟩, ⟨inferInstance, finiteGroup_isMoore⟩⟩
  have hF : groupFellRank ((A n)) (withDihedralFactorsRankDomain B hMooreB n) =
      ((omega0 * (m : Ordinal.{1}) + 1 : Ordinal.{1}) : WithTop Ordinal.{1}) :=
    (withDihedralFactors_fellRank B hMooreB hB n).trans
      (secondFamilyFellRank_eq m h k hk hmk p hp hpk r hr hB)
  have hP := withDihedralFactors_pedersenRank B hMooreB (m + 1) 1 Nat.one_pos
    (by simpa only [Nat.cast_one] using secondFamilyPedersenRank m h k hk hmk p hp hpk r hr) n
  refine ⟨((fellRank_product ((A n)) (gammaGroup l hl) hGL).2 (gamma_fellRank l hl)).trans hF, ?_⟩
  have heq : m + 1 + n + 0 = m + n + 1 := by omega
  simpa only [heq, Nat.one_mul] using
    groupPedersenRank_product_finite_tails ((A n)) (gammaGroup l hl) hGL (m + 1 + n) 0 1 l
      Nat.one_pos hl hP
      (by simpa only [Nat.cast_zero, mul_zero, zero_add] using gamma_pedersenRank l hl)

end SecondFamilyRows
end Papers.PedersenFellMooreRanks
