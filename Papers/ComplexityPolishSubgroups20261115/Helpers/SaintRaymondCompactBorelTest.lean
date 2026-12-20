module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.CompactCarrierFractionalTransfer
public import Papers.ComplexityPolishSubgroups20261115.Helpers.LimitDifferenceCofinalBlocks

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.SaintRaymondRealizations

open BorelHierarchy Set Topology TopologicalSpace BidualImages
open scoped Ordinal

/-- The rank of Saint Raymond's multiplicative class `α + 2` in the manuscript. -/
def multiplicativeRank (a : CountableOrdinal) : Ordinal.{0} := 1 + a.val + 2

theorem two_lt_multiplicativeRank (a : CountableOrdinal) :
    2 < multiplicativeRank a := by
  have h : (1 : Ordinal.{0}) ≤ 1 + a.val := le_self_add
  calc
    (2 : Ordinal.{0}) < 2 + 1 := lt_add_one 2
    _ = 1 + 2 := by norm_num
    _ ≤ multiplicativeRank a := add_le_add_left h 2

private theorem isSigma_iUnion_above_one {X : Type*} [TopologicalSpace X]
    {b : Ordinal.{0}} (hb : 1 < b) (D : ℕ → Set X) (hD : ∀ n, IsSigma X b (D n)) :
    IsSigma X b (⋃ n, D n) := by
  choose K r hK hCover using fun n ↦ (hD n).exists_iUnion_lowerPi hb
  have hEq : (⋃ n, D n) = ⋃ p : ℕ × ℕ, K p.1 p.2 := by
    ext x
    simp only [hCover, mem_iUnion, Prod.exists]
  rw [hEq]
  exact IsSigma.iUnion_lowerPi (zero_lt_one.trans hb) _ (fun p ↦ r p.1 p.2)
    (fun p ↦ hK p.1 p.2)

/-- An exact additive set in a σ-compact carrier gives a compact test
for the exact multiplicative class of the same rank, above level two. -/
theorem exists_compact_pi_not_sigma_of_sigmaCompact_carrier {X : Type*} [PseudoMetricSpace X]
    [T2Space X] {A U : Set X} (hU : IsSigmaCompact U) (hAU : A ⊆ U) {b : Ordinal.{0}}
    (hb : 2 < b) (hSigma : IsSigma X b A) (hNotPi : ¬ IsPi X b A) :
    ∃ K : Set X, IsCompact K ∧
      IsPi K b (Subtype.val ⁻¹' Aᶜ) ∧ ¬ IsSigma K b (Subtype.val ⁻¹' Aᶜ) := by
  classical
  obtain ⟨K, hK, hCover⟩ := hU
  have hPi : IsPi X b Aᶜ := by simpa only [IsPi, compl_compl] using hSigma
  have hPi' (n : ℕ) : IsPi (K n) b (Subtype.val ⁻¹' Aᶜ) :=
    hPi.preimage continuous_subtype_val
  by_contra! hNone
  have hSlice (n : ℕ) : IsSigma X b (K n ∩ Aᶜ) := by
    have h := (hNone (K n) (hK n) (hPi' n)).image_closedSubtype
      ((by norm_num : (1 : Ordinal.{0}) < 2).trans hb) (hK n).isClosed
    have hImage : Subtype.val '' (Subtype.val ⁻¹' Aᶜ : Set (K n)) = K n ∩ Aᶜ := by
      ext x
      exact ⟨fun ⟨y, hy, he⟩ ↦ he ▸ ⟨y.property, hy⟩,
        fun hx ↦ ⟨⟨x, hx.1⟩, hx.2, rfl⟩⟩
    rwa [hImage] at h
  have hOutside : IsSigma X b Uᶜ := IsSigma.compl_at X
    (isSigma_two_of_isSigmaCompact ⟨K, hK, hCover⟩) (by norm_num) hb
  let D : ℕ → Set X
    | 0 => Uᶜ
    | n + 1 => K n ∩ Aᶜ
  have hD (n : ℕ) : IsSigma X b (D n) := by
    cases n with
    | zero => exact hOutside
    | succ n => exact hSlice n
  have hEq : (⋃ n, D n) = Aᶜ := by
    ext x
    constructor
    · intro hx
      obtain ⟨n, hx⟩ := mem_iUnion.mp hx
      cases n with
      | zero => exact fun h ↦ hx (hAU h)
      | succ n => exact hx.2
    · intro hx
      by_cases hxU : x ∈ U
      · rw [← hCover] at hxU
        obtain ⟨n, hn⟩ := mem_iUnion.mp hxU
        exact mem_iUnion.mpr ⟨n + 1, hn, hx⟩
      · exact mem_iUnion.mpr ⟨0, hxU⟩
  apply hNotPi
  change IsSigma X b Aᶜ
  rw [← hEq]
  exact isSigma_iUnion_above_one ((by norm_num : (1 : Ordinal.{0}) < 2).trans hb) D hD

attribute [local instance] AdditiveHilbertRangeWitness.instNormedAddCommGroup
  AdditiveHilbertRangeWitness.instNormedSpace

/-- The checked exact additive compact ranges generate the required
compact metrizable strict-multiplicative test at every source index. -/
theorem exists_compact_pi_not_sigma_at_multiplicativeRank (a : CountableOrdinal) :
    ∃ K : Set RealSequenceHilbert, IsCompact K ∧
      ∃ B : Set K, IsPi K (multiplicativeRank a) B ∧ ¬ IsSigma K (multiplicativeRank a) B := by
  obtain ⟨W, _⟩ := exists_norm_le_one_additiveHilbertRangeWitness a.succ
  obtain ⟨U, hU, hSub⟩ := exists_isSigmaCompact_superset_compactOperator_range W.operator W.compact
  have hb : 1 + a.succ.val + 1 = multiplicativeRank a := by
    change 1 + (a.val + 1) + 1 = 1 + a.val + 2
    simp only [add_assoc, one_add_one_eq_two]
  have hSigma := W.range_sigma
  have hNotPi := W.range_not_pi
  rw [hb] at hSigma hNotPi
  obtain ⟨K, hK, hPi, hNot⟩ :=
    exists_compact_pi_not_sigma_of_sigmaCompact_carrier hU hSub
      (two_lt_multiplicativeRank a) hSigma hNotPi
  exact ⟨K, hK, _, hPi, hNot⟩

/-- The compact-space trace assertion of Saint Raymond's Theorem 23,
with the same ambient operator range as in its upper-bound statement. -/
def CompactPiUniversal (F : Type*) [TopologicalSpace F] (b : Ordinal.{0}) (A : Set F) : Prop :=
  ∀ (K : Type) [TopologicalSpace K] [CompactSpace K] [MetrizableSpace K] (B : Set K),
    IsPi K b B → ∃ f : K → F, IsEmbedding f ∧ f ⁻¹' A = B

/-- The source's compact-space reductions force the dual exclusion from
the local compact Borel test. -/
theorem not_isSigma_of_compactPiUniversal {F : Type*} [TopologicalSpace F] (a : CountableOrdinal)
    {A : Set F} (hA : CompactPiUniversal F (multiplicativeRank a) A) :
    ¬ IsSigma F (multiplicativeRank a) A := by
  intro hSigma
  obtain ⟨K, hK, B, hPi, hNot⟩ := exists_compact_pi_not_sigma_at_multiplicativeRank a
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨f, hf, hPre⟩ := hA K B hPi
  exact hNot (hPre ▸ hSigma.preimage hf.continuous)

end Papers.ComplexityPolishSubgroups20261115.SaintRaymondRealizations
