module
public import Papers.PedersenFellMooreRanks.Helpers.FirstFamilyZeroOrbit
public import Papers.PedersenFellMooreRanks.Helpers.FirstFamilyOrbitDimensions
public import Papers.PedersenFellMooreRanks.Helpers.TrivialCharacterFiber

/-! # First-family dimension levels and finite filtration

Paper-owned proof helpers for the first-family Pedersen rank. No literature axiom is introduced.
-/

@[expose] public section

namespace Papers.PedersenFellMooreRanks
open Set
variable (m k : ℕ) (h : Assumptions.first_family_parameters m k)
  (p : ℕ) (hp : p.Prime) (hpk : Nat.ModEq k p 1)
  (r : (ZMod p)ˣ) (hr : orderOf r = k)
local notation "P" => firstFamilyPrime m k h p hp hpk r hr
local notation "FF" => FirstFamilyFiniteGroup m k h p hp hpk r hr
local notation "GA" => firstFamilyGroupAction m k h p hp hpk r hr
local notation "GG" => firstFamilyGroup m k h p hp hpk r hr
local notation "rc" => firstFamilyCodimension m k h p hp hpk r hr

/-- For [dimensions m and k](hyp:m,k) satisfying [0 < m < k](hyp:h), a [prime p](hyp:p,hp)
with [p congruent to 1 modulo k](hyp:hpk), and [a unit r modulo p](hyp:r) of
[order k](hyp:hr), the [dimension level at a nonnegative exponent a](hyp:a) is
[k squared times the auxiliary family prime raised to a](goal). -/
noncomputable def firstFamilyDimensionLevel (a : ℕ) : ℕ := k^2 * P^a

/-- For the first-family parameters,
[the dimension levels increase strictly with their nonnegative exponent](goal). -/
lemma firstFamilyDimensionLevel_strictMono :
    StrictMono (firstFamilyDimensionLevel m k h p hp hpk r hr) := by
  intro a b hab
  have hP : 1 < P := (firstFamilyPrimeFact m k h p hp hpk r hr).out.one_lt
  have hk : 0 < k := Nat.lt_trans h.1 h.2
  exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hP hab) (pow_pos hk 2)

/-- For the first-family parameters,
[every dimension level, including the level at exponent zero, is greater than k](goal). -/
lemma firstFamilyDimensionLevel_gt_k (a : ℕ) :
    k < firstFamilyDimensionLevel m k h p hp hpk r hr a := by
  have hk : 1 < k := by have hm := h.1; have hmk := h.2; omega
  have hP : 0 < P := (firstFamilyPrimeFact m k h p hp hpk r hr).out.pos
  have hpow : 1 ≤ P^a := by have := pow_pos hP a; omega
  change k < k^2 * P^a
  have hsq : k < k^2 := by nlinarith
  exact lt_of_lt_of_le hsq (by simpa using Nat.mul_le_mul_left (k^2) hpow)

/-- For the first-family parameters,
[the natural weight of an irreducible representation class q equals the complex
dimension of its chosen representative](goal). -/
lemma firstFamilyNaturalWeight_eq_finrank (q : UnitaryDual GG) :
    groupNaturalWeight GG q = Module.finrank ℂ (Quotient.out q).1.H := by
  let : FiniteDimensional ℂ (Quotient.out q).1.H :=
    semidirectGroup_moore _ _ GA (Quotient.out q)
  unfold groupNaturalWeight groupDimension
  simp only [HilbertRepresentation.hilbertDimension, if_pos (inferInstance :
    FiniteDimensional ℂ (Quotient.out q).1.H), ENat.toNat_natCast]

/-- For the first-family parameters,
[each irreducible representation class either lies over the trivial vector character
and has natural weight at most k, or lies over the character of a nonzero vector x
and has natural weight equal to the dimension level at the codimension of x](goal). -/
lemma firstFamilyNaturalWeight_cases (q : UnitaryDual GG) :
    (q ∈ trivialCharacterDualFiber (Multiplicative (Fin k → ℂ)) FF GA ∧ groupNaturalWeight GG q ≤ k) ∨
      ∃ x : {x : Fin k → ℂ // x ≠ 0},
        classLiesOver (Multiplicative (Fin k → ℂ)) FF GA q (complexCharacterIdentification k x.1) ∧
        groupNaturalWeight GG q = firstFamilyDimensionLevel m k h p hp hpk r hr (rc x) := by
  classical
  let π := Quotient.out q
  obtain ⟨χ, hχ⟩ := semidirect_irreducible_liesOver (Multiplicative (Fin k → ℂ)) FF GA π
  let x : Fin k → ℂ := (complexCharacterIdentification k).symm χ
  have heq : complexCharacterIdentification k x = χ := (complexCharacterIdentification k).apply_symm_apply χ
  have hx : liesOver (Multiplicative (Fin k → ℂ)) FF GA π (complexCharacterIdentification k x) := by
    rw [heq]
    exact hχ
  by_cases hz : x = 0
  · have hx0 : liesOver (Multiplicative (Fin k → ℂ)) FF GA π (complexCharacterIdentification k 0) := by
      simpa only [hz] using hx
    refine Or.inl ⟨?_, ?_⟩
    · change liesOver (Multiplicative (Fin k → ℂ)) FF GA π (1 : PontryaginDual (Multiplicative (Fin k → ℂ)))
      rw [← complexCharacterIdentification_zero k]
      exact hx0
    · rw [firstFamilyNaturalWeight_eq_finrank]
      exact firstFamily_zero_character_finrank_le m k h p hp hpk r hr π hx0
  · refine Or.inr ⟨⟨x, hz⟩, hx, ?_⟩
    exact (firstFamilyNaturalWeight_eq_finrank m k h p hp hpk r hr q).trans
      (firstFamily_irreducible_finrank_of_liesOver m k h p hp hpk r hr π ⟨x, hz⟩ hx)



/-- Fix [a nonzero complex coordinate vector x](hyp:x). For the first-family parameters, if
[an irreducible representation class q lies over the character of a nonzero vector x](hyp:hx),
then [its natural weight equals the dimension level at the codimension of x](goal). -/
lemma firstFamilyNaturalWeight_of_liesOver (q : UnitaryDual GG)
    (x : {x : Fin k → ℂ // x ≠ 0})
    (hx : classLiesOver (Multiplicative (Fin k → ℂ)) FF GA q (complexCharacterIdentification k x.1)) :
    groupNaturalWeight GG q = firstFamilyDimensionLevel m k h p hp hpk r hr (rc x) :=
  (firstFamilyNaturalWeight_eq_finrank m k h p hp hpk r hr q).trans
    (firstFamily_irreducible_finrank_of_liesOver m k h p hp hpk r hr (Quotient.out q) x hx)

/-- For the first-family parameters,
[an irreducible representation class lies over the trivial vector character if and
only if its natural weight is at most k](goal). -/
lemma firstFamily_zeroFiber_iff_weight_le (q : UnitaryDual GG) :
    q ∈ trivialCharacterDualFiber (Multiplicative (Fin k → ℂ)) FF GA ↔ groupNaturalWeight GG q ≤ k := by
  constructor
  · intro hq
    have hx0 : liesOver (Multiplicative (Fin k → ℂ)) FF GA (Quotient.out q)
        (complexCharacterIdentification k 0) := by
      change liesOver (Multiplicative (Fin k → ℂ)) FF GA (Quotient.out q)
        (1 : PontryaginDual (Multiplicative (Fin k → ℂ))) at hq
      simpa only [complexCharacterIdentification_zero] using hq
    rw [firstFamilyNaturalWeight_eq_finrank]
    exact firstFamily_zero_character_finrank_le m k h p hp hpk r hr (Quotient.out q) hx0
  · intro hq
    rcases firstFamilyNaturalWeight_cases m k h p hp hpk r hr q with hzero | ⟨x, hx, hw⟩
    · exact hzero.1
    · have hgt := firstFamilyDimensionLevel_gt_k m k h p hp hpk r hr (rc x)
      omega

/-- For [dimensions m and k](hyp:m,k) with [0 < m < k](hyp:h), a [prime p](hyp:p,hp)
satisfying [p congruent to 1 modulo k](hyp:hpk), and [a unit r modulo p](hyp:r) of
[order k](hyp:hr), the [weight filtration](goal) at [a nonnegative index n](hyp:n)
contains [the representation classes of weight at most the dimension level at m minus n
when n is less than m](step:1), [exactly the classes over the trivial vector character
when n equals m](step:2), and [no classes when n exceeds m](step:3). -/
noncomputable def firstFamilyWeightFiltration (n : ℕ) : Set (UnitaryDual GG) :=
  if n < m then {q | groupNaturalWeight GG q ≤ firstFamilyDimensionLevel m k h p hp hpk r hr (m-n)}
  else if n = m then trivialCharacterDualFiber (Multiplicative (Fin k → ℂ)) FF GA else ∅

/-- For the first-family parameters,
[the weight filtration at index zero is the whole unitary dual](goal). -/
lemma firstFamilyWeightFiltration_zero :
    firstFamilyWeightFiltration m k h p hp hpk r hr 0 = Set.univ := by
  rw [firstFamilyWeightFiltration, if_pos h.1]
  apply Set.eq_univ_of_forall
  intro q
  change groupNaturalWeight GG q ≤ firstFamilyDimensionLevel m k h p hp hpk r hr (m-0)
  rw [Nat.sub_zero]
  rcases firstFamilyNaturalWeight_cases m k h p hp hpk r hr q with hz | ⟨x, hx, hw⟩
  · exact hz.2.trans (firstFamilyDimensionLevel_gt_k m k h p hp hpk r hr m).le
  · rw [hw]
    exact (firstFamilyDimensionLevel_strictMono m k h p hp hpk r hr).monotone
      (firstFamilyCodimension_bounds m k h p hp hpk r hr x).2

/-- For the first-family parameters,
[the weight filtration at index m is precisely the fiber over the trivial vector character](goal). -/
lemma firstFamilyWeightFiltration_last :
    firstFamilyWeightFiltration m k h p hp hpk r hr m =
      trivialCharacterDualFiber (Multiplicative (Fin k → ℂ)) FF GA := by
  exact (if_neg (lt_irrefl m)).trans (if_pos rfl)

/-- For the first-family parameters,
[the weight filtration at index m plus one is empty](goal). -/
lemma firstFamilyWeightFiltration_empty :
    firstFamilyWeightFiltration m k h p hp hpk r hr (m+1) = ∅ := by
  exact (if_neg (show ¬m+1<m by omega)).trans (if_neg (by omega))

/-- For the first-family parameters, if
[n is at most m](hyp:hn), then [the entire fiber over the trivial vector character
is contained in the weight filtration at index n](goal). -/
lemma firstFamilyWeightFiltration_zeroFiber_subset (n : ℕ) (hn : n ≤ m) :
    trivialCharacterDualFiber (Multiplicative (Fin k → ℂ)) FF GA ⊆
      firstFamilyWeightFiltration m k h p hp hpk r hr n := by
  intro q hq
  by_cases hlt : n < m
  · rw [firstFamilyWeightFiltration, if_pos hlt]
    exact ((firstFamily_zeroFiber_iff_weight_le m k h p hp hpk r hr q).mp hq).trans
      (firstFamilyDimensionLevel_gt_k m k h p hp hpk r hr (m-n)).le
  · have heq : n = m := by omega
    rw [heq, firstFamilyWeightFiltration_last]
    exact hq

/-- For the first-family parameters,
[for every nonnegative n less than m plus one, the weight filtration at index n plus
one is contained in the filtration at index n](goal). -/
lemma firstFamilyWeightFiltration_nest :
    ∀ n < m+1, firstFamilyWeightFiltration m k h p hp hpk r hr (n+1) ⊆
      firstFamilyWeightFiltration m k h p hp hpk r hr n := by
  intro n hn q hq
  by_cases hnext : n+1 < m
  · have hnlt : n < m := by omega
    rw [firstFamilyWeightFiltration, if_pos hnext] at hq
    rw [firstFamilyWeightFiltration, if_pos hnlt]
    exact hq.trans ((firstFamilyDimensionLevel_strictMono m k h p hp hpk r hr).monotone (by omega))
  · by_cases heq : n+1 = m
    · rw [heq, firstFamilyWeightFiltration_last] at hq
      exact firstFamilyWeightFiltration_zeroFiber_subset m k h p hp hpk r hr n (by omega) hq
    · have heq' : n = m := by omega
      rw [heq', firstFamilyWeightFiltration_empty] at hq
      exact hq.elim

end Papers.PedersenFellMooreRanks
