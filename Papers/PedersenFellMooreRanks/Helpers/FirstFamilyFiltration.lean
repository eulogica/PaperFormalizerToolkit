module
public import Papers.PedersenFellMooreRanks.Helpers.FirstFamilyWeights
public import Papers.PedersenFellMooreRanks.Helpers.FirstFamilyOriginGeometry
public import Papers.PedersenFellMooreRanks.Helpers.SemidirectConvergence
public import Papers.PedersenFellMooreRanks.Helpers.FiniteWeightFiltration

/-! # Identification of the actual first-family derivative filtration

Paper-owned proof helpers for the first-family Pedersen rank. No literature axiom is introduced.
-/

@[expose] public section

namespace Papers.PedersenFellMooreRanks
open Set Filter
open scoped Topology
variable (m k : ℕ) (h : Assumptions.first_family_parameters m k)
  (p : ℕ) (hp : p.Prime) (hpk : Nat.ModEq k p 1)
  (r : (ZMod p)ˣ) (hr : orderOf r = k)
local notation "FF" => FirstFamilyFiniteGroup m k h p hp hpk r hr
local notation "GA" => firstFamilyGroupAction m k h p hp hpk r hr
local notation "GG" => firstFamilyGroup m k h p hp hpk r hr
local notation "rc" => firstFamilyCodimension m k h p hp hpk r hr
local notation "d" => firstFamilyDimensionLevel m k h p hp hpk r hr

/-- Fix [a nonzero complex coordinate vector x](hyp:x). Assume the first-family parameters satisfy 0 < m < k, p is prime,
p is congruent to 1 modulo k, and r has order k.
If [q lies over the character associated with the nonzero vector x](hyp:hx) and
[the codimension of x is less than m](hyp:hrx), then [there is a sequence converging to q
whose natural weights all equal the dimension level at the codimension of x plus one](goal). -/
lemma firstFamily_higher_weight_lift_sequence
    (q : UnitaryDual GG) (x : {x : Fin k → ℂ // x ≠ 0})
    (hx : classLiesOver (Multiplicative (Fin k → ℂ)) FF GA q (complexCharacterIdentification k x.1))
    (hrx : rc x < m) :
    ∃ s : ℕ → UnitaryDual GG, Tendsto s atTop (𝓝 q) ∧
      ∀ i, groupNaturalWeight GG (s i) = d (rc x + 1) := by
  obtain ⟨z, hz, hzr⟩ := firstFamily_exists_rank_succ_sequence m k h p hp hpk r hr x hrx
  let ζ : ℕ → SemidirectCharacters (Multiplicative (Fin k → ℂ)) FF GA :=
    fun i ↦ complexCharacterIdentification k (z i).1
  have hζ : Tendsto ζ atTop (𝓝 (complexCharacterIdentification k x.1)) := by
    change Tendsto (fun i ↦ complexCharacterIdentification k (z i).1) atTop
      (𝓝 (complexCharacterIdentification k x.1 : PontryaginDual (Multiplicative (Fin k → ℂ))))
    exact (((complexCharacterIdentification k).continuous.comp continuous_subtype_val).tendsto x).comp hz
  obtain ⟨s, hs, hsq⟩ := semidirect_exists_convergent_liesOver_lifts
    (Multiplicative (Fin k → ℂ)) FF GA q ζ (complexCharacterIdentification k x.1) hx hζ
  refine ⟨s, hsq, fun i ↦ ?_⟩
  exact (firstFamilyNaturalWeight_of_liesOver m k h p hp hpk r hr (s i) (z i) (hs i)).trans
    (congrArg d (hzr i))

/-- Under the first-family inequalities 0 < m < k, primality of p,
the congruence p = 1 modulo k, and order k for r, if
[q lies in the fibre over the trivial character](hyp:hq), then [q is the limit of a sequence
whose natural weights all equal the first dimension level](goal). -/
lemma firstFamily_rank_one_lift_sequence
    (q : UnitaryDual GG)
    (hq : q ∈ trivialCharacterDualFiber (Multiplicative (Fin k → ℂ)) FF GA) :
    ∃ s : ℕ → UnitaryDual GG, Tendsto s atTop (𝓝 q) ∧
      ∀ i, groupNaturalWeight GG (s i) = d 1 := by
  obtain ⟨z, hz, hzr⟩ := firstFamily_exists_rank_one_sequence m k h p hp hpk r hr
  let ζ : ℕ → SemidirectCharacters (Multiplicative (Fin k → ℂ)) FF GA :=
    fun i ↦ complexCharacterIdentification k (z i).1
  have hζ : Tendsto ζ atTop (𝓝 (complexCharacterIdentification k 0)) := by
    change Tendsto (fun i ↦ complexCharacterIdentification k (z i).1) atTop
      (𝓝 (complexCharacterIdentification k 0 : PontryaginDual (Multiplicative (Fin k → ℂ))))
    exact ((complexCharacterIdentification k).continuous.tendsto 0).comp hz
  have hx : classLiesOver (Multiplicative (Fin k → ℂ)) FF GA q (complexCharacterIdentification k 0) := by
    change classLiesOver (Multiplicative (Fin k → ℂ)) FF GA q (1 : PontryaginDual (Multiplicative (Fin k → ℂ))) at hq
    rw [complexCharacterIdentification_zero]
    exact hq
  obtain ⟨s, hs, hsq⟩ := semidirect_exists_convergent_liesOver_lifts
    (Multiplicative (Fin k → ℂ)) FF GA q ζ (complexCharacterIdentification k 0) hx hζ
  refine ⟨s, hsq, fun i ↦ ?_⟩
  exact (firstFamilyNaturalWeight_of_liesOver m k h p hp hpk r hr (s i) (z i) (hs i)).trans
    (congrArg d (hzr i))



/-- Assume 0 < m < k, p is prime, p is 1 modulo k, and
r has order k. If [n is less than m](hyp:hn) and [q belongs to filtration stage n
but not stage n + 1](hyp:hq), then [the natural weight of q is the dimension level
at m minus n](goal). -/
lemma firstFamilyWeightFiltration_layer_weight
    (n : ℕ) (hn : n < m) (q : UnitaryDual GG)
    (hq : q ∈ firstFamilyWeightFiltration m k h p hp hpk r hr n \
      firstFamilyWeightFiltration m k h p hp hpk r hr (n+1)) :
    groupNaturalWeight GG q = d (m-n) := by
  have hwle : groupNaturalWeight GG q ≤ d (m-n) := by
    simpa only [firstFamilyWeightFiltration, if_pos hn, Set.mem_ofPred_eq] using hq.1
  rcases firstFamilyNaturalWeight_cases m k h p hp hpk r hr q with hz | ⟨x, hx, hw⟩
  · exact (hq.2 (firstFamilyWeightFiltration_zeroFiber_subset m k h p hp hpk r hr
      (n+1) (by omega) hz.1)).elim
  · have hrc : rc x ≤ m-n := (firstFamilyDimensionLevel_strictMono m k h p hp hpk r hr).le_iff_le.mp
        (by simpa only [hw] using hwle)
    have heq : rc x = m-n := by
      by_contra hne
      have hlt : rc x < m-n := by omega
      by_cases hnnext : n+1 < m
      · have hle : rc x ≤ m-(n+1) := by omega
        apply hq.2
        rw [firstFamilyWeightFiltration, if_pos hnnext]
        exact hw.le.trans ((firstFamilyDimensionLevel_strictMono m k h p hp hpk r hr).monotone hle)
      · have hpos := (firstFamilyCodimension_bounds m k h p hp hpk r hr x).1
        omega
    exact hw.trans (congrArg d heq)

/-- In a topological space where singletons are closed, if [Y is finite](hyp:hY) and
[x belongs to Y](hyp:hx), then [the natural-number-valued function w is locally constant
at x when restricted to Y](goal). -/
lemma finiteSet_mem_localConstancyLocus {X : Type*} [TopologicalSpace X] [T1Space X]
    (w : X → ℕ) (Y : Set X) (hY : Y.Finite) (x : X) (hx : x ∈ Y) :
    x ∈ localConstancyLocus w Y := by
  refine ⟨hx, (Y \ {x})ᶜ, (hY.sdiff : (Y \ {x}).Finite).isClosed.isOpen_compl, ?_, ?_⟩
  · simp
  · intro y hy
    have heq : y = x := by
      by_contra hne
      exact hy.1 ⟨hy.2, by simpa only [Set.mem_singleton_iff] using hne⟩
    exact congrArg w heq

/-- If 0 < m < k, p is prime, p is 1 modulo k, and
r has order k, then [at every stage n below m + 1, every point removed at the
next stage is a point of local constancy of the natural weight on stage n](goal). -/
lemma firstFamilyWeightFiltration_loc :
    ∀ n < m+1, ∀ q ∈ firstFamilyWeightFiltration m k h p hp hpk r hr n \
      firstFamilyWeightFiltration m k h p hp hpk r hr (n+1),
      q ∈ localConstancyLocus (groupNaturalWeight GG)
        (firstFamilyWeightFiltration m k h p hp hpk r hr n) := by
  intro n hn q hq
  have hpre : PreliminarySpace (UnitaryDual GG) (groupNaturalWeight GG) :=
    groupDual_preliminary GG ⟨inferInstance, semidirectGroup_moore _ _ GA⟩
  by_cases hnlt : n < m
  · apply preliminary_maximum_mem_localConstancyLocus (groupNaturalWeight GG) hpre _ q hq.1
    intro y hy
    rw [firstFamilyWeightFiltration_layer_weight m k h p hp hpk r hr n hnlt q hq]
    simpa only [firstFamilyWeightFiltration, if_pos hnlt, Set.mem_ofPred_eq] using hy
  · have heq : n = m := by omega
    subst n
    rw [firstFamilyWeightFiltration_last] at hq ⊢
    have hT1 := preliminarySpace_t1Space (groupNaturalWeight GG) hpre
    let := hT1
    apply finiteSet_mem_localConstancyLocus _ _ _ q hq.1
    exact Set.finite_coe_iff.mp (trivialCharacterDualFiber_finite _ _ GA)



/-- Assume 0 < m < k, p is prime, p is 1 modulo k, and
r has order k. Then [for every n below m + 1 and every q in stage n + 1,
there is a sequence in stage n converging to q, each of whose terms has natural weight
different from that of q](goal). -/
lemma firstFamilyWeightFiltration_seq :
    ∀ n < m+1, ∀ q ∈ firstFamilyWeightFiltration m k h p hp hpk r hr (n+1),
      ∃ s : ℕ → UnitaryDual GG, Tendsto s atTop (𝓝 q) ∧
        ∀ i, s i ∈ firstFamilyWeightFiltration m k h p hp hpk r hr n ∧
          groupNaturalWeight GG (s i) ≠ groupNaturalWeight GG q := by
  intro n hn q hq
  have hnlt : n < m := by
    by_contra hnot
    have heq : n = m := by omega
    rw [heq, firstFamilyWeightFiltration_empty] at hq
    exact hq.elim
  rcases firstFamilyNaturalWeight_cases m k h p hp hpk r hr q with hz | ⟨x, hx, hw⟩
  · obtain ⟨s, hs, hsw⟩ := firstFamily_rank_one_lift_sequence m k h p hp hpk r hr q hz.1
    refine ⟨s, hs, fun i ↦ ⟨?_, ?_⟩⟩
    · rw [firstFamilyWeightFiltration, if_pos hnlt]
      exact (hsw i).le.trans ((firstFamilyDimensionLevel_strictMono m k h p hp hpk r hr).monotone (by omega))
    · have hbig := firstFamilyDimensionLevel_gt_k m k h p hp hpk r hr 1
      have hsmall := hz.2
      rw [hsw i]
      omega
  · have hrc : rc x ≤ m-(n+1) := by
      by_cases hnext : n+1 < m
      · rw [firstFamilyWeightFiltration, if_pos hnext] at hq
        exact (firstFamilyDimensionLevel_strictMono m k h p hp hpk r hr).le_iff_le.mp
          (hw.symm.le.trans hq)
      · have heq : n+1 = m := by omega
        rw [heq, firstFamilyWeightFiltration_last] at hq
        have hsmall := (firstFamily_zeroFiber_iff_weight_le m k h p hp hpk r hr q).mp hq
        have hbig := firstFamilyDimensionLevel_gt_k m k h p hp hpk r hr (rc x)
        omega
    obtain ⟨s, hs, hsw⟩ := firstFamily_higher_weight_lift_sequence m k h p hp hpk r hr q x hx (by omega)
    refine ⟨s, hs, fun i ↦ ⟨?_, ?_⟩⟩
    · rw [firstFamilyWeightFiltration, if_pos hnlt]
      exact (hsw i).le.trans ((firstFamilyDimensionLevel_strictMono m k h p hp hpk r hr).monotone (by omega))
    · rw [hsw i, hw]
      exact ne_of_gt ((firstFamilyDimensionLevel_strictMono m k h p hp hpk r hr) (Nat.lt_succ_self _))

/-- Under 0 < m < k, primality of p, p congruent to 1 modulo k,
and order k for r, [for every n at most m + 1, the n-th derivative obtained by
repeatedly removing points of local constancy of the natural weight is exactly stage n
of the first-family weight filtration](goal). -/
lemma firstFamilyWeightFiltration_derivative :
    ∀ n ≤ m+1, weightDerivative (groupNaturalWeight GG) (n : Ordinal.{1}) =
      firstFamilyWeightFiltration m k h p hp hpk r hr n :=
  weightDerivative_eq_of_finiteFiltration _ _ _
    (firstFamilyWeightFiltration_zero m k h p hp hpk r hr)
    (firstFamilyWeightFiltration_nest m k h p hp hpk r hr)
    (firstFamilyWeightFiltration_loc m k h p hp hpk r hr)
    (firstFamilyWeightFiltration_seq m k h p hp hpk r hr)

/-- If 0 < m < k, p is prime, p is 1 modulo k, and
r has order k, then [q has point order m for the natural weight exactly when
q lies in the fibre over the trivial character](goal). -/
lemma firstFamilyWeightFiltration_last_pointOrder_iff (q : UnitaryDual GG) :
    pointOrder (groupNaturalWeight GG) q = (m : Ordinal.{1}) ↔
      q ∈ trivialCharacterDualFiber (Multiplicative (Fin k → ℂ)) FF GA := by
  constructor
  · intro horder
    have hpre : PreliminarySpace (UnitaryDual GG) (groupNaturalWeight GG) :=
      groupDual_preliminary GG ⟨inferInstance, semidirectGroup_moore _ _ GA⟩
    have hmem := (mem_weightDerivative_iff_le_pointOrder _ hpre q (m : Ordinal.{1})).mpr horder.ge
    rw [firstFamilyWeightFiltration_derivative m k h p hp hpk r hr m (by omega),
      firstFamilyWeightFiltration_last] at hmem
    exact hmem
  · intro hq
    apply pointOrder_eq_of_finiteFiltration _ _ _
      (firstFamilyWeightFiltration_zero m k h p hp hpk r hr)
      (firstFamilyWeightFiltration_nest m k h p hp hpk r hr)
      (firstFamilyWeightFiltration_loc m k h p hp hpk r hr)
      (firstFamilyWeightFiltration_seq m k h p hp hpk r hr) m (by omega)
    rw [firstFamilyWeightFiltration_last, firstFamilyWeightFiltration_empty]
    exact ⟨hq, Set.notMem_empty _⟩

end Papers.PedersenFellMooreRanks
