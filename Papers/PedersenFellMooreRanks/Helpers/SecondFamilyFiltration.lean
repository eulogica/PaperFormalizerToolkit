module
public import Papers.PedersenFellMooreRanks.Helpers.SecondFamilyWeights
public import Papers.PedersenFellMooreRanks.Helpers.FirstFamilyOriginGeometry
public import Papers.PedersenFellMooreRanks.Helpers.SemidirectConvergence
public import Papers.PedersenFellMooreRanks.Helpers.FiniteWeightFiltration

/-! # 
Identification of every second-family derivative layer

These paper-owned helpers retain the concrete second-family action and introduce no axioms.
-/

@[expose] public section
noncomputable section

namespace Papers.PedersenFellMooreRanks
open Set Filter
open scoped Topology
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

/-- Fix [a nonzero complex coordinate vector x](hyp:x). Suppose m is positive, k is prime, m is less than k,
p is prime, p is one modulo k, and r has order k.
If [q lies over the character with nonzero vector coordinate x and scalar coordinate w](hyp:hx)
and [the first-family stabilizer codimension of x is less than m](hyp:hrx), then
[q is the limit of a sequence whose natural weights all equal k squared times p raised
to one more than that codimension](goal). -/
lemma secondFamily_higher_weight_lift_sequence
    (q : UnitaryDual GG) (x : {x : Fin k → ℂ // x ≠ 0}) (w : ℂ)
    (hx : classLiesOver (Multiplicative ((Fin k → ℂ) × ℂ)) FF GA q (χ (x.1, w)))
    (hrx : rc x < m) :
    ∃ s : ℕ → UnitaryDual GG, Tendsto s atTop (𝓝 q) ∧
      ∀ i, groupNaturalWeight GG (s i) = d (rc x + 1) := by
  obtain ⟨z, hz, hzr⟩ := firstFamily_exists_rank_succ_sequence m k HH p hp hpk r hr x hrx
  let ζ : ℕ → SemidirectCharacters (Multiplicative ((Fin k → ℂ) × ℂ)) FF GA :=
    fun i ↦ χ ((z i).1, w)
  have hζ : Tendsto ζ atTop (𝓝 (χ (x.1, w))) := by
    exact ((secondFamilyCharacterIdentification k).continuous.tendsto (x.1, w)).comp
      ((continuous_subtype_val.tendsto x).comp hz |>.prodMk_nhds tendsto_const_nhds)
  obtain ⟨s, hs, hsq⟩ := semidirect_exists_convergent_liesOver_lifts
    (Multiplicative ((Fin k → ℂ) × ℂ)) FF GA q ζ (χ (x.1, w)) hx hζ
  refine ⟨s, hsq, fun i ↦ ?_⟩
  exact (secondFamilyNaturalWeight_of_liesOver m h k hk hmk p hp hpk r hr
    (s i) (z i) w (hs i)).trans (congrArg d (hzr i))

/-- Assume m is positive, k is prime, m is less than k,
p is prime, p is one modulo k, and r has order k.
If [q lies over the character with zero vector coordinate and scalar coordinate w](hyp:hq),
then [q is the limit of a sequence whose natural weights all equal k squared times p](goal). -/
lemma secondFamily_rank_one_lift_sequence
    (q : UnitaryDual GG) (w : ℂ)
    (hq : classLiesOver (Multiplicative ((Fin k → ℂ) × ℂ)) FF GA q (χ (0, w))) :
    ∃ s : ℕ → UnitaryDual GG, Tendsto s atTop (𝓝 q) ∧
      ∀ i, groupNaturalWeight GG (s i) = d 1 := by
  obtain ⟨z, hz, hzr⟩ := firstFamily_exists_rank_one_sequence m k HH p hp hpk r hr
  let ζ : ℕ → SemidirectCharacters (Multiplicative ((Fin k → ℂ) × ℂ)) FF GA :=
    fun i ↦ χ ((z i).1, w)
  have hζ : Tendsto ζ atTop (𝓝 (χ (0, w))) :=
    ((secondFamilyCharacterIdentification k).continuous.tendsto (0, w)).comp
      (hz.prodMk_nhds tendsto_const_nhds)
  obtain ⟨s, hs, hsq⟩ := semidirect_exists_convergent_liesOver_lifts
    (Multiplicative ((Fin k → ℂ) × ℂ)) FF GA q ζ (χ (0, w)) hq hζ
  refine ⟨s, hsq, fun i ↦ ?_⟩
  exact (secondFamilyNaturalWeight_of_liesOver m h k hk hmk p hp hpk r hr
    (s i) (z i) w (hs i)).trans (congrArg d (hzr i))

/-- If m is positive, k is prime, m is less than k,
p is prime, p is one modulo k, r has order k, and
[q has natural weight one](hyp:hq), then [q is the limit of a sequence of irreducible
representation classes whose natural weights all equal k](goal). -/
lemma secondFamily_small_higher_weight_lift_sequence
    (q : UnitaryDual GG) (hq : groupNaturalWeight GG q = 1) :
    ∃ s : ℕ → UnitaryDual GG, Tendsto s atTop (𝓝 q) ∧
      ∀ i, groupNaturalWeight GG (s i) = k := by
  let w : ℕ → ℂ := fun n ↦ 1 / ((n : ℂ)+1)
  have hw : ∀ n, w n ≠ 0 := by
    intro n
    apply one_div_ne_zero
    exact_mod_cast (Nat.succ_ne_zero n)
  let ζ : ℕ → SemidirectCharacters (Multiplicative ((Fin k → ℂ) × ℂ)) FF GA :=
    fun i ↦ χ (0, w i)
  have hζ : Tendsto ζ atTop (𝓝 (χ (0, 0))) :=
    ((secondFamilyCharacterIdentification k).continuous.tendsto (0, 0)).comp
      (tendsto_const_nhds.prodMk_nhds (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)))
  obtain ⟨s, hs, hsq⟩ := semidirect_exists_convergent_liesOver_lifts
    (Multiplicative ((Fin k → ℂ) × ℂ)) FF GA q ζ (χ (0, 0))
    (secondFamily_weight_one_liesOver_zero m h k hk hmk p hp hpk r hr q hq) hζ
  exact ⟨s, hsq, fun i ↦ secondFamilyNaturalWeight_of_zero_nonzero
    m h k hk hmk p hp hpk r hr (s i) (w i) (hw i) (hs i)⟩

/-- Assume m is positive, k is prime, m is less than k,
p is prime, p is one modulo k, and r has order k.
If [n is less than m](hyp:hn) and [q belongs to filtration stage n but not stage n + 1](hyp:hq),
then [the natural weight of q is k squared times p raised to m minus n](goal). -/
lemma secondFamilyWeightFiltration_layer_weight
    (n : ℕ) (hn : n < m) (q : UnitaryDual GG)
    (hq : q ∈ secondFamilyWeightFiltration m h k hk hmk p hp hpk r hr n \
      secondFamilyWeightFiltration m h k hk hmk p hp hpk r hr (n + 1)) :
    groupNaturalWeight GG q = d (m-n) := by
  have hwle : groupNaturalWeight GG q ≤ d (m-n) := by
    simpa only [secondFamilyWeightFiltration, if_pos hn, Set.mem_ofPred_eq] using hq.1
  rcases secondFamilyNaturalWeight_cases m h k hk hmk p hp hpk r hr q with
    ⟨hw, hdim⟩ | ⟨x, w, hx, hdim⟩
  · have hsmall : groupNaturalWeight GG q ≤ k := hdim.elim (fun h1 ↦ h1.le.trans hk.pos) (·.le)
    exact (hq.2 (secondFamilyWeightFiltration_small_subset m h k hk hmk p hp hpk r hr
      (n + 1) (by omega) q hsmall)).elim
  · have hrc : rc x ≤ m-n :=
      (firstFamilyDimensionLevel_strictMono m k HH p hp hpk r hr).le_iff_le.mp
        (by simpa only [hdim] using hwle)
    have heq : rc x = m-n := by
      by_contra hne
      have hlt : rc x < m-n := by omega
      by_cases hnext : n + 1 < m
      · apply hq.2
        rw [secondFamilyWeightFiltration, if_pos hnext]
        exact hdim.le.trans
          ((firstFamilyDimensionLevel_strictMono m k HH p hp hpk r hr).monotone (by omega))
      · have hpos := (firstFamilyCodimension_bounds m k HH p hp hpk r hr x).1
        omega
    exact hdim.trans (congrArg d heq)

/-- Under positivity of m, primality of k, m less than k,
primality of p, p congruent to one modulo k, and order k for r,
if [q belongs to filtration stage m but not stage m + 1](hyp:hq), then
[the natural weight of q equals k](goal). -/
lemma secondFamilyWeightFiltration_tail_layer_weight (q : UnitaryDual GG)
    (hq : q ∈ secondFamilyWeightFiltration m h k hk hmk p hp hpk r hr m \
      secondFamilyWeightFiltration m h k hk hmk p hp hpk r hr (m + 1)) :
    groupNaturalWeight GG q = k := by
  rw [secondFamilyWeightFiltration_tail, secondFamilyWeightFiltration_last] at hq
  rcases secondFamilyNaturalWeight_cases m h k hk hmk p hp hpk r hr q with
    ⟨hw, hdim⟩ | ⟨x, w, hx, hdim⟩
  · exact hdim.resolve_left hq.2
  · have hbig := firstFamilyDimensionLevel_gt_k m k HH p hp hpk r hr (rc x)
    have hsmall : groupNaturalWeight GG q ≤ k := hq.1
    omega

/-- If m is positive, k is prime, m is less than k,
p is prime, p is one modulo k, and r has order k, then
[at every stage n less than m + 2, the natural weight is locally constant within stage n
at each point belonging to stage n but not stage n + 1](goal). -/
lemma secondFamilyWeightFiltration_loc :
    ∀ n < m + 2, ∀ q ∈ secondFamilyWeightFiltration m h k hk hmk p hp hpk r hr n \
      secondFamilyWeightFiltration m h k hk hmk p hp hpk r hr (n + 1),
      q ∈ localConstancyLocus (groupNaturalWeight GG)
        (secondFamilyWeightFiltration m h k hk hmk p hp hpk r hr n) := by
  intro n hn q hq
  have hpre : PreliminarySpace (UnitaryDual GG) (groupNaturalWeight GG) :=
    groupDual_preliminary GG ⟨inferInstance, semidirectGroup_moore _ _ GA⟩
  by_cases hnlt : n < m
  · apply preliminary_maximum_mem_localConstancyLocus (groupNaturalWeight GG) hpre _ q hq.1
    intro y hy
    rw [secondFamilyWeightFiltration_layer_weight m h k hk hmk p hp hpk r hr n hnlt q hq]
    simpa only [secondFamilyWeightFiltration, if_pos hnlt, Set.mem_ofPred_eq] using hy
  · by_cases hnm : n = m
    · subst n
      apply preliminary_maximum_mem_localConstancyLocus (groupNaturalWeight GG) hpre _ q hq.1
      intro y hy
      rw [secondFamilyWeightFiltration_tail_layer_weight m h k hk hmk p hp hpk r hr q hq]
      rw [secondFamilyWeightFiltration_tail] at hy
      exact hy
    · have heq : n = m + 1 := by omega
      subst n
      rw [secondFamilyWeightFiltration_last] at hq ⊢
      refine ⟨hq.1, univ, isOpen_univ, Set.mem_univ _, ?_⟩
      intro y hy
      exact hy.2.trans hq.1.symm

/-- Assuming m is positive, k is prime, m is less than k,
p is prime, p is one modulo k, and r has order k,
[for each n less than m + 2 and each point q of filtration stage n + 1, there is a
sequence converging to q whose terms lie in stage n and all have natural weight different
from that of q](goal). -/
lemma secondFamilyWeightFiltration_seq :
    ∀ n < m + 2, ∀ q ∈ secondFamilyWeightFiltration m h k hk hmk p hp hpk r hr (n + 1),
      ∃ s : ℕ → UnitaryDual GG, Tendsto s atTop (𝓝 q) ∧
        ∀ i, s i ∈ secondFamilyWeightFiltration m h k hk hmk p hp hpk r hr n ∧
          groupNaturalWeight GG (s i) ≠ groupNaturalWeight GG q := by
  intro n hn q hq
  by_cases hnlt : n < m
  · rcases secondFamilyNaturalWeight_cases m h k hk hmk p hp hpk r hr q with
      ⟨⟨w, hw⟩, hdim⟩ | ⟨x, w, hx, hdim⟩
    · obtain ⟨s, hs, hsw⟩ := secondFamily_rank_one_lift_sequence m h k hk hmk p hp hpk r hr q w hw
      refine ⟨s, hs, fun i ↦ ⟨?_, ?_⟩⟩
      · rw [secondFamilyWeightFiltration, if_pos hnlt]
        exact (hsw i).le.trans
          ((firstFamilyDimensionLevel_strictMono m k HH p hp hpk r hr).monotone (by omega))
      · have hbig := firstFamilyDimensionLevel_gt_k m k HH p hp hpk r hr 1
        rw [hsw i]
        rcases hdim with h1 | hk' <;> omega
    · have hrc : rc x ≤ m-(n + 1) := by
        by_cases hnext : n + 1 < m
        · rw [secondFamilyWeightFiltration, if_pos hnext] at hq
          exact (firstFamilyDimensionLevel_strictMono m k HH p hp hpk r hr).le_iff_le.mp
            (hdim.symm.le.trans hq)
        · have heq : n + 1 = m := by omega
          rw [heq, secondFamilyWeightFiltration_tail] at hq
          have hbig := firstFamilyDimensionLevel_gt_k m k HH p hp hpk r hr (rc x)
          have hsmall : groupNaturalWeight GG q ≤ k := hq
          omega
      obtain ⟨s, hs, hsw⟩ := secondFamily_higher_weight_lift_sequence
        m h k hk hmk p hp hpk r hr q x w hx (by omega)
      refine ⟨s, hs, fun i ↦ ⟨?_, ?_⟩⟩
      · rw [secondFamilyWeightFiltration, if_pos hnlt]
        exact (hsw i).le.trans
          ((firstFamilyDimensionLevel_strictMono m k HH p hp hpk r hr).monotone (by omega))
      · rw [hsw i, hdim]
        exact ne_of_gt
          ((firstFamilyDimensionLevel_strictMono m k HH p hp hpk r hr) (Nat.lt_succ_self _))
  · by_cases hnm : n = m
    · subst n
      rw [secondFamilyWeightFiltration_last] at hq
      obtain ⟨s, hs, hsw⟩ := secondFamily_small_higher_weight_lift_sequence
        m h k hk hmk p hp hpk r hr q hq
      refine ⟨s, hs, fun i ↦ ⟨?_, ?_⟩⟩
      · rw [secondFamilyWeightFiltration_tail]
        exact (hsw i).le
      · rw [hsw i, hq]
        exact hk.one_lt.ne'
    · have heq : n = m + 1 := by omega
      rw [heq, show m + 1 + 1=m + 2 by omega, secondFamilyWeightFiltration_empty] at hq
      exact hq.elim

/-- If m is positive, k is prime, m is less than k,
p is prime, p is one modulo k, and r has order k, then
[for every n at most m + 2, the n-th iterated weight derivative of the unitary dual
equals stage n of the second-family weight filtration](goal). -/
lemma secondFamilyWeightFiltration_derivative :
    ∀ n ≤ m + 2, weightDerivative (groupNaturalWeight GG) (n : Ordinal.{1}) =
      secondFamilyWeightFiltration m h k hk hmk p hp hpk r hr n :=
  weightDerivative_eq_of_finiteFiltration _ _ _
    (secondFamilyWeightFiltration_zero m h k hk hmk p hp hpk r hr)
    (secondFamilyWeightFiltration_nest m h k hk hmk p hp hpk r hr)
    (secondFamilyWeightFiltration_loc m h k hk hmk p hp hpk r hr)
    (secondFamilyWeightFiltration_seq m h k hk hmk p hp hpk r hr)

end Papers.PedersenFellMooreRanks


