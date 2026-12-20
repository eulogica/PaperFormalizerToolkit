module
public import Papers.PedersenFellMooreRanks.Helpers.ClassificationFamilies

/-! # All admissible ordinal pairs from the full finite-product table
-/

@[expose] public section
noncomputable section

namespace Papers.PedersenFellMooreRanks
open Ordinal Set

/-- If [the ordinal β is less than ω²](hyp:hβ), then
[β = ω · a + b for some nonnegative integers a and b](goal). -/
lemma ordinal_lt_omega_sq_normalForm (β : Ordinal.{1}) (hβ : β < omega0 ^ 2) :
    ∃ a b : ℕ, β = omega0 * (a : Ordinal.{1}) + (b : Ordinal.{1}) := by
  have hdiv : β / omega0 < omega0 :=
    (lt_mul_iff_div_lt omega0_ne_zero).mp (by simpa only [pow_two] using hβ)
  obtain ⟨a, ha⟩ := lt_omega0.mp hdiv
  obtain ⟨b, hb⟩ := lt_omega0.mp (mod_lt β omega0_ne_zero)
  exact ⟨a, b, by simpa only [ha, hb] using (div_add_mod β omega0).symm⟩

/-- If [ω · m + (m + 1) is at most ω · a + b, with m, a, and b nonnegative
integers](hyp:h), then [m is at most a](goal). -/
lemma ordinal_block_le_of_rank_lower (m a b : ℕ)
    (h : omega0 * (m : Ordinal.{1}) + ((m + 1 : ℕ) : Ordinal.{1}) ≤
      omega0 * (a : Ordinal.{1}) + (b : Ordinal.{1})) : m ≤ a := by
  by_contra hma
  have ham : a + 1 ≤ m := by omega
  have hamCast : ((a + 1 : ℕ) : Ordinal.{1}) ≤ (m : Ordinal.{1}) := by exact_mod_cast ham
  have hupper : omega0 * (a : Ordinal.{1}) + (b : Ordinal.{1}) <
      omega0 * (m : Ordinal.{1}) := by
    calc
      _ < omega0 * ((a + 1 : ℕ) : Ordinal.{1}) := by
        simpa only [Nat.cast_add, Nat.cast_one, mul_add_one] using
          (add_lt_add_iff_left (omega0 * (a : Ordinal.{1}))).mpr (natCast_lt_omega0 b)
      _ ≤ _ := mul_le_mul_right hamCast omega0
  exact (not_lt_of_ge (le_self_add.trans h)) hupper

/-- If [k is positive](hyp:hk) and [a finite product realizes Fell rank α and Pedersen
rank ω · n + 1](hyp:h), then [a finite product realizes Fell rank α and Pedersen
rank ω · n + k](goal). -/
lemma rankPairRealizableByProducts_change_tail {α : Ordinal.{1}}
    (n k : ℕ) (hk : 0 < k)
    (h : RankPairRealizableByProducts α (omega0 * (n : Ordinal.{1}) + 1)) :
    RankPairRealizableByProducts α (omega0 * (n : Ordinal.{1}) + (k : Ordinal.{1})) := by
  simpa only [Nat.add_zero, Nat.one_mul] using
    rankPairRealizableByProducts_prod_finite n 1 0 k Nat.one_pos hk
      (by simpa only [Nat.cast_one] using h)
      (by simpa only [Nat.cast_zero, mul_zero, zero_add] using
        gamma_rankPairRealizableByProducts k hk)

/-- If [some nonnegative integer m satisfies α = ω · m + 1 and
ω · m + (m + 1) ≤ β < ω²](hyp:h), then [a finite product of realization factors
realizes Fell rank α and Pedersen rank β](goal). -/
lemma admissibleRankPair_realizableByProducts (α β : Ordinal.{1})
    (h : AdmissibleRankPair α β) : RankPairRealizableByProducts α β := by
  obtain ⟨m, hα, hlow, hβ⟩ := h
  obtain ⟨a, b, hβab⟩ := ordinal_lt_omega_sq_normalForm β hβ
  rw [hα, hβab]
  rw [hβab] at hlow
  have hma := ordinal_block_le_of_rank_lower m a b hlow
  by_cases hm : m = 0
  · subst m
    by_cases hb : b = 0
    · subst b
      have ha : 0 < a := by
        by_contra hnot
        have ha0 : a = 0 := by omega
        simp only [ha0, Nat.cast_zero, Nat.cast_one, mul_zero, zero_add] at hlow
        exact (not_le_of_gt (zero_lt_one : (0 : Ordinal.{1}) < 1)) hlow
      have hg := gamma_rankPairRealizableByProducts 1 Nat.one_pos
      have hbase : RankPairRealizableByProducts 1
          (omega0 * ((0 : ℕ) : Ordinal.{1}) + ((1 : ℕ) : Ordinal.{1})) := by simpa using hg
      have hpow := rankPairRealizableByProducts_dihedral_iter 0 1 Nat.one_pos hbase (a - 1)
      have hlim := rankPairRealizableByProducts_su2 (a - 1) 1 Nat.one_pos
        (by simpa only [Nat.zero_add] using hpow)
      have haeq : a - 1 + 1 = a := by omega
      simpa only [haeq, Nat.cast_zero, mul_zero, zero_add, add_zero] using hlim
    · have hbpos : 0 < b := by omega
      have hg := gamma_rankPairRealizableByProducts 1 Nat.one_pos
      have hbase : RankPairRealizableByProducts 1
          (omega0 * ((0 : ℕ) : Ordinal.{1}) + ((1 : ℕ) : Ordinal.{1})) := by simpa using hg
      have hpow := rankPairRealizableByProducts_dihedral_iter 0 1 Nat.one_pos hbase a
      have htail := rankPairRealizableByProducts_change_tail a b hbpos
        (by simpa only [Nat.zero_add, Nat.cast_one] using hpow)
      simpa only [Nat.cast_zero, mul_zero, zero_add] using htail
  · have hmpos : 0 < m := by omega
    by_cases ham : a = m
    · subst a
      have hb : m + 1 ≤ b := by
        exact_mod_cast ((add_le_add_iff_left (omega0 * (m : Ordinal.{1}))).mp hlow)
      exact firstFamily_rankPairRealizableByProducts m b hmpos (by omega)
    · have hma' : m + 1 ≤ a := by omega
      by_cases hb : b = 0
      · subst b
        by_cases ha1 : a = m + 1
        · have hA := firstFamily_rankPairRealizableByProducts m (m + 1) hmpos (by omega)
          have hlim := rankPairRealizableByProducts_su2 m (m + 1) (by omega) hA
          simpa only [ha1, Nat.cast_zero, add_zero] using hlim
        · have ha2 : m + 2 ≤ a := by omega
          have hB := secondFamily_rankPairRealizableByProducts m hmpos
          have hpow := rankPairRealizableByProducts_dihedral_iter (m + 1) 1 Nat.one_pos
            (by simpa only [Nat.cast_one] using hB) (a-(m + 2))
          have hindex : m + 1+(a-(m + 2))+1 = a := by omega
          have hlim := rankPairRealizableByProducts_su2 (m + 1+(a-(m + 2))) 1 Nat.one_pos hpow
          simpa only [hindex, Nat.cast_zero, add_zero] using hlim
      · have hbpos : 0 < b := by omega
        have hB := secondFamily_rankPairRealizableByProducts m hmpos
        have hpow := rankPairRealizableByProducts_dihedral_iter (m + 1) 1 Nat.one_pos
          (by simpa only [Nat.cast_one] using hB) (a-(m + 1))
        have hindex : m + 1+(a-(m + 1)) = a := by omega
        have htail := rankPairRealizableByProducts_change_tail a b hbpos
          (by simpa only [hindex, Nat.cast_one] using hpow)
        exact htail

end Papers.PedersenFellMooreRanks
