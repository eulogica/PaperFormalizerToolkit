module
public import Papers.PedersenFellMooreRanks.Helpers.SecondFamilyDimensions
public import Papers.PedersenFellMooreRanks.Helpers.FirstFamilyWeights

/-! # 
Second-family dimension levels and the concrete finite filtration

These paper-owned helpers retain the concrete second-family action and introduce no axioms.
-/

@[expose] public section
noncomputable section

namespace Papers.PedersenFellMooreRanks
open Set
variable (m : ℕ) (h : Assumptions.second_family_parameter m)
  (k : ℕ) (hk : k.Prime) (hmk : m < k)
  (p : ℕ) (hp : p.Prime) (hpk : Nat.ModEq k p 1)
  (r : (ZMod p)ˣ) (hr : orderOf r = k)
local notation "HH" => secondFamilyParameterProof m k h hk hmk
local notation "FF" => SecondFamilyFiniteGroup m h k hk hmk p hp hpk r hr
local notation "GA" => secondFamilyGroupAction m h k hk hmk p hp hpk r hr
local notation "GG" => secondFamilyGroup m h k hk hmk p hp hpk r hr
local notation "rc" => firstFamilyCodimension m k HH p hp hpk r hr
local notation "d" => firstFamilyDimensionLevel m k HH p hp hpk r hr
local notation "χ" => secondFamilyCharacterIdentification k

/-- If m is positive, k is prime, m < k,
p is prime, p is congruent to 1 modulo k, and
r has order k, then [the natural weight of any irreducible representation
class q equals the complex dimension of its chosen representative](goal). -/
lemma secondFamilyNaturalWeight_eq_finrank (q : UnitaryDual GG) :
    groupNaturalWeight GG q = Module.finrank ℂ (Quotient.out q).1.H := by
  let : FiniteDimensional ℂ (Quotient.out q).1.H :=
    semidirectGroup_moore _ _ GA (Quotient.out q)
  unfold groupNaturalWeight groupDimension
  simp only [HilbertRepresentation.hilbertDimension, if_pos (inferInstance :
    FiniteDimensional ℂ (Quotient.out q).1.H), ENat.toNat_natCast]

/-- Fix [a nonzero complex coordinate vector x](hyp:x). If m is positive, k is prime, m < k,
p is prime, p is congruent to 1 modulo k, and
r has order k, and [q lies over the character with nonzero vector x
and extra coordinate w](hyp:hx), then [the natural weight of q is the first-family
dimension level indexed by the codimension associated with x](goal). -/
lemma secondFamilyNaturalWeight_of_liesOver (q : UnitaryDual GG)
    (x : {x : Fin k → ℂ // x ≠ 0}) (w : ℂ)
    (hx : classLiesOver (Multiplicative ((Fin k → ℂ) × ℂ)) FF GA q (χ (x.1, w))) :
    groupNaturalWeight GG q = d (rc x) :=
  (secondFamilyNaturalWeight_eq_finrank m h k hk hmk p hp hpk r hr q).trans
    (secondFamily_irreducible_finrank_of_nonzero m h k hk hmk p hp hpk r hr (Quotient.out q) x w hx)

/-- If m is positive, k is prime, m < k,
p is prime, p is congruent to 1 modulo k, and
r has order k, with [w nonzero](hyp:hw) and [q lying over the character
with zero vector and extra coordinate w](hyp:hx), then [the natural weight of q is k](goal). -/
lemma secondFamilyNaturalWeight_of_zero_nonzero (q : UnitaryDual GG) (w : ℂ) (hw : w ≠ 0)
    (hx : classLiesOver (Multiplicative ((Fin k → ℂ) × ℂ)) FF GA q (χ (0, w))) :
    groupNaturalWeight GG q = k :=
  (secondFamilyNaturalWeight_eq_finrank m h k hk hmk p hp hpk r hr q).trans
    (secondFamily_irreducible_finrank_of_zero_nonzero m h k hk hmk p hp hpk r hr
      (Quotient.out q) w hw hx)

/-- If m is positive, k is prime, m < k,
p is prime, p is congruent to 1 modulo k, and
r has order k, and [q lies over a character with zero vector and extra
coordinate w](hyp:hx), then [the natural weight of q is either one or k](goal). -/
lemma secondFamilyNaturalWeight_of_zero_first (q : UnitaryDual GG) (w : ℂ)
    (hx : classLiesOver (Multiplicative ((Fin k → ℂ) × ℂ)) FF GA q (χ (0, w))) :
    groupNaturalWeight GG q = 1 ∨ groupNaturalWeight GG q = k := by
  by_cases hw : w = 0
  · subst w
    have hdim := secondFamily_irreducible_finrank_of_zero_zero m h k hk hmk p hp hpk r hr
      (Quotient.out q) hx
    rw [secondFamilyNaturalWeight_eq_finrank]
    exact hdim
  · exact Or.inr (secondFamilyNaturalWeight_of_zero_nonzero m h k hk hmk p hp hpk r hr q w hw hx)

/-- If m is positive, k is prime, m < k,
p is prime, p is congruent to 1 modulo k, and
r has order k, then [each irreducible class q either lies over a character
with zero vector and has weight one or k, or lies over a character with nonzero vector x
and some extra coordinate w and has weight equal to the first-family dimension level
at the codimension associated with x](goal). -/
lemma secondFamilyNaturalWeight_cases (q : UnitaryDual GG) :
    ((∃ w : ℂ, classLiesOver (Multiplicative ((Fin k → ℂ) × ℂ)) FF GA q (χ (0, w))) ∧
      (groupNaturalWeight GG q = 1 ∨ groupNaturalWeight GG q = k)) ∨
      ∃ (x : {x : Fin k → ℂ // x ≠ 0}) (w : ℂ),
        classLiesOver (Multiplicative ((Fin k → ℂ) × ℂ)) FF GA q (χ (x.1, w)) ∧
        groupNaturalWeight GG q = d (rc x) := by
  classical
  obtain ⟨ψ, hψ⟩ := semidirect_irreducible_liesOver (Multiplicative ((Fin k → ℂ) × ℂ)) FF GA
    (Quotient.out q)
  let a := (secondFamilyCharacterIdentification k).symm ψ
  have ha : classLiesOver (Multiplicative ((Fin k → ℂ) × ℂ)) FF GA q (χ a) := by
    rw [show χ a = ψ from (secondFamilyCharacterIdentification k).apply_symm_apply ψ]
    exact hψ
  by_cases hx : a.1 = 0
  · have ha0 : classLiesOver (Multiplicative ((Fin k → ℂ) × ℂ)) FF GA q (χ (0, a.2)) := by
      have heq : a = (0, a.2) := Prod.ext hx rfl
      rw [← heq]
      exact ha
    exact Or.inl ⟨⟨a.2, ha0⟩,
      secondFamilyNaturalWeight_of_zero_first m h k hk hmk p hp hpk r hr q a.2 ha0⟩
  · exact Or.inr ⟨⟨a.1, hx⟩, a.2, ha,
      secondFamilyNaturalWeight_of_liesOver m h k hk hmk p hp hpk r hr q ⟨a.1, hx⟩ a.2 ha⟩

/-- If m is positive, k is prime, m < k,
p is prime, p is congruent to 1 modulo k, and
r has order k, and [the irreducible class q has natural weight one](hyp:hq),
then [q lies over the trivial character, whose vector and extra coordinate are both zero](goal). -/
lemma secondFamily_weight_one_liesOver_zero (q : UnitaryDual GG)
    (hq : groupNaturalWeight GG q = 1) :
    classLiesOver (Multiplicative ((Fin k → ℂ) × ℂ)) FF GA q (χ (0, 0)) := by
  rcases secondFamilyNaturalWeight_cases m h k hk hmk p hp hpk r hr q with
    ⟨⟨w, hw⟩, hdim⟩ | ⟨x, w, hw, hdim⟩
  · by_cases h0 : w = 0
    · simpa only [h0] using hw
    · have hd := secondFamilyNaturalWeight_of_zero_nonzero m h k hk hmk p hp hpk r hr q w h0 hw
      have hk1 := hk.one_lt
      omega
  · have hd := firstFamilyDimensionLevel_gt_k m k HH p hp hpk r hr (rc x)
    have hk1 := hk.one_lt
    omega

/-- For [a positive integer m](hyp:m,h), [a prime k larger than m](hyp:k,hk,hmk),
[a prime p](hyp:p,hp) with [p congruent to 1 modulo k](hyp:hpk),
[a unit r modulo p](hyp:r) of [order k](hyp:hr), and [a nonnegative stage n](hyp:n),
the [weight filtration at stage n](goal) consists of [classes of weight at most the
first-family dimension level at m minus n when n < m](step:1), [classes of weight at
most k when n = m](step:2), [classes of weight one when n = m + 1](step:3), and
[no classes at all later stages](step:4). -/
noncomputable def secondFamilyWeightFiltration (n : ℕ) : Set (UnitaryDual GG) :=
  if n < m then {q | groupNaturalWeight GG q ≤ d (m-n)}
  else if n = m then {q | groupNaturalWeight GG q ≤ k}
  else if n = m + 1 then {q | groupNaturalWeight GG q = 1} else ∅

/-- If m is positive, k is prime, m < k,
p is prime, p is congruent to 1 modulo k, and
r has order k, then [stage zero of the weight filtration is the entire
unitary dual of the second-family group](goal). -/
lemma secondFamilyWeightFiltration_zero :
    secondFamilyWeightFiltration m h k hk hmk p hp hpk r hr 0 = univ := by
  rw [secondFamilyWeightFiltration, if_pos (show 0 < m from h)]
  apply Set.eq_univ_of_forall
  intro q
  change groupNaturalWeight GG q ≤ d (m-0)
  rw [Nat.sub_zero]
  rcases secondFamilyNaturalWeight_cases m h k hk hmk p hp hpk r hr q with
    ⟨hw, hdim⟩ | ⟨x, w, hx, hdim⟩
  · have hsmall : groupNaturalWeight GG q ≤ k := hdim.elim (fun h1 ↦ h1.le.trans hk.pos) (·.le)
    exact hsmall.trans (firstFamilyDimensionLevel_gt_k m k HH p hp hpk r hr m).le
  · rw [hdim]
    exact (firstFamilyDimensionLevel_strictMono m k HH p hp hpk r hr).monotone
      (firstFamilyCodimension_bounds m k HH p hp hpk r hr x).2

/-- If m is positive, k is prime, m < k,
p is prime, p is congruent to 1 modulo k, and
r has order k, then [stage m of the weight filtration consists exactly
of the irreducible representation classes with natural weight at most k](goal). -/
lemma secondFamilyWeightFiltration_tail :
    secondFamilyWeightFiltration m h k hk hmk p hp hpk r hr m =
      {q | groupNaturalWeight GG q ≤ k} := by
  exact (if_neg (lt_irrefl m)).trans (if_pos rfl)

/-- If m is positive, k is prime, m < k,
p is prime, p is congruent to 1 modulo k, and
r has order k, then [stage m + 1 of the weight filtration consists exactly
of the irreducible representation classes with natural weight one](goal). -/
lemma secondFamilyWeightFiltration_last :
    secondFamilyWeightFiltration m h k hk hmk p hp hpk r hr (m + 1) =
      {q | groupNaturalWeight GG q = 1} := by
  simp only [secondFamilyWeightFiltration, show ¬m + 1<m by omega,
    show ¬m + 1=m by omega, ↓reduceIte]

/-- If m is positive, k is prime, m < k,
p is prime, p is congruent to 1 modulo k, and
r has order k, then [stage m + 2 of the weight filtration is empty](goal). -/
lemma secondFamilyWeightFiltration_empty :
    secondFamilyWeightFiltration m h k hk hmk p hp hpk r hr (m + 2) = ∅ := by
  simp only [secondFamilyWeightFiltration, show ¬m + 2<m by omega,
    show ¬m + 2=m by omega, show ¬m + 2=m + 1 by omega, ↓reduceIte]

/-- If m is positive, k is prime, m < k,
p is prime, p is congruent to 1 modulo k, and
r has order k, then whenever [n is at most m](hyp:hn) and
[the natural weight of q is at most k](hyp:hq), [q belongs to stage n of the
weight filtration](goal). -/
lemma secondFamilyWeightFiltration_small_subset (n : ℕ) (hn : n ≤ m) (q : UnitaryDual GG)
    (hq : groupNaturalWeight GG q ≤ k) :
    q ∈ secondFamilyWeightFiltration m h k hk hmk p hp hpk r hr n := by
  by_cases hlt : n < m
  · rw [secondFamilyWeightFiltration, if_pos hlt]
    exact hq.trans (firstFamilyDimensionLevel_gt_k m k HH p hp hpk r hr (m-n)).le
  · have heq : n = m := by omega
    rw [heq, secondFamilyWeightFiltration_tail]
    exact hq

/-- If m is positive, k is prime, m < k,
p is prime, p is congruent to 1 modulo k, and
r has order k, then [for every nonnegative n less than m + 2,
stage n + 1 of the weight filtration is contained in stage n](goal). -/
lemma secondFamilyWeightFiltration_nest :
    ∀ n < m + 2, secondFamilyWeightFiltration m h k hk hmk p hp hpk r hr (n + 1) ⊆
      secondFamilyWeightFiltration m h k hk hmk p hp hpk r hr n := by
  intro n hn q hq
  by_cases hnext : n + 1 < m
  · have hnlt : n < m := by omega
    rw [secondFamilyWeightFiltration, if_pos hnext] at hq
    rw [secondFamilyWeightFiltration, if_pos hnlt]
    exact hq.trans ((firstFamilyDimensionLevel_strictMono m k HH p hp hpk r hr).monotone (by omega))
  · by_cases heq : n + 1 = m
    · rw [heq, secondFamilyWeightFiltration_tail] at hq
      exact secondFamilyWeightFiltration_small_subset m h k hk hmk p hp hpk r hr n (by omega) q hq
    · by_cases heq' : n + 1 = m + 1
      · have hnm : n = m := by omega
        rw [heq', secondFamilyWeightFiltration_last] at hq
        rw [hnm, secondFamilyWeightFiltration_tail]
        exact hq.le.trans hk.pos
      · have hnm : n = m + 1 := by omega
        rw [hnm, show m + 1 + 1=m + 2 by omega, secondFamilyWeightFiltration_empty] at hq
        exact hq.elim

end Papers.PedersenFellMooreRanks



