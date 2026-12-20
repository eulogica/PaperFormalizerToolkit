module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.BorelMonotonicity
public import Papers.ComplexityPolishSubgroups20261115.Foundations.DualDifferenceCollapse
public import Papers.ComplexityPolishSubgroups20261115.Foundations.VaughtBasis
public import Papers.ComplexityPolishSubgroups20261115.Foundations.VaughtCountableOperations
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiStageMinimality

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Topology TopologicalSpace
open scoped Ordinal

namespace BorelHierarchy

variable {Y : Type*} [PseudoMetricSpace Y]

/-- A multiplicative class at a positive successor is a countable intersection of sets in
the preceding additive class. -/
theorem IsPi.exists_iInter_isSigma {r : Ordinal.{0}} {L : Set Y} (hr : 0 < r)
    (hL : IsPi Y (r + 1) L) : ∃ D : ℕ → Set Y, (∀ n, IsSigma Y r (D n)) ∧ L = ⋂ n, D n := by
  have split : ∀ {β : Ordinal.{0}} {B : Set Y}, IsSigma Y β B → β = r + 1 →
      ∃ D : ℕ → Set Y, (∀ n, IsPi Y r (D n)) ∧ B = ⋃ n, D n := by
    intro β B h
    cases h with
    | openSet _ =>
        intro he
        have hOne : (1 : Ordinal.{0}) ≤ r := Order.one_le_iff_ne_zero.mpr (ne_of_gt hr)
        exact ((ne_of_lt (hOne.trans_lt (lt_add_one r))) he).elim
    | lowerUnion ranks D hRanks hTerms =>
        intro he
        refine ⟨D, ?_, rfl⟩
        intro n
        have hBound : ranks n ≤ r := by
          have hLt : ranks n < r + 1 := he ▸ (hRanks n).2
          exact le_of_not_gt (fun hGt ↦ (not_le_of_gt hLt) (Order.add_one_le_of_lt hGt))
        exact IsPi.mono (hTerms n) (hRanks n).1 hBound
  obtain ⟨D, hD, he⟩ := split hL rfl
  refine ⟨fun n ↦ (D n)ᶜ, hD, ?_⟩
  simpa only [compl_compl, compl_iUnion] using congrArg (fun B : Set Y ↦ Bᶜ) he

end BorelHierarchy

section PolishGroup

variable {G : Type*} [Group G] [PseudoMetricSpace G] [IsTopologicalGroup G] [PolishSpace G]

/-- The comeagre transform over a Polish subgroup fixes any subgroup that contains it. -/
theorem PolishSubgroup.star_univ_subgroup (H : PolishSubgroup G) (L : Subgroup G)
    (hHL : H.subgroup ≤ L) :
    letI : TopologicalSpace H.subgroup := H.topology
    letI : MulAction H.subgroup G := PolishSubgroup.intrinsicLeftAction H
    VaughtTransforms.star (univ : Set H.subgroup) (L : Set G) = (L : Set G) := by
  let : TopologicalSpace H.subgroup := H.topology
  let : PolishSpace H.subgroup := H.polish
  let : MulAction H.subgroup G := PolishSubgroup.intrinsicLeftAction H
  ext x
  have hIff (h : H.subgroup) : h • x ∈ L ↔ x ∈ L := by
    change (h : G) * x ∈ L ↔ x ∈ L
    constructor
    · intro hMem
      simpa only [inv_mul_cancel_left] using (L.mul_mem (L.inv_mem (hHL h.property)) hMem)
    · exact L.mul_mem (hHL h.property)
  change IsMeagre {g : H.subgroup | g ∈ univ ∧ g • x ∉ L} ↔ x ∈ L
  have heq : {g : H.subgroup | g ∈ univ ∧ g • x ∉ L} = {g : H.subgroup | x ∉ L} := by
    ext g
    simp only [mem_ofPred_eq, mem_univ, true_and, hIff g]
  rw [heq]
  by_cases hx : x ∈ L
  · simpa [hx] using (IsMeagre.empty : IsMeagre (∅ : Set H.subgroup))
  · simpa [hx] using (not_isMeagre_of_isOpen (isOpen_univ : IsOpen (univ : Set H.subgroup)) univ_nonempty)

/-- Equation (3.5) in the proof of Farah–Solecki's Theorem 3.1 applied to a subgroup competitor.
The stage bound on additive-class Vaught transforms is an explicit premise. -/
theorem relative_isPi_two_of_vaughtOpen (H S : PolishSubgroup G) (L : Subgroup G)
    (hHL : H.subgroup ≤ L) (r : Ordinal.{0}) (hr : 0 < r)
    (hL : BorelHierarchy.IsPi G (r + 1) (L : Set G)) :
    letI : TopologicalSpace H.subgroup := H.topology
    letI : TopologicalSpace S.subgroup := S.topology
    letI : MulAction H.subgroup G := PolishSubgroup.intrinsicLeftAction H
    (∀ (U : Set H.subgroup) (A : Set G), IsOpen U → BorelHierarchy.IsSigma G r A →
      IsOpen (S.subgroup.subtype ⁻¹' VaughtTransforms.delta U A)) →
    BorelHierarchy.IsPi S.subgroup 2 (L.comap S.subgroup.subtype : Set S.subgroup) := by
  let : TopologicalSpace H.subgroup := H.topology
  let : TopologicalSpace S.subgroup := S.topology
  let : PolishSpace H.subgroup := H.polish
  let : MulAction H.subgroup G := PolishSubgroup.intrinsicLeftAction H
  let : ContinuousSMul H.subgroup G := PolishSubgroup.intrinsicLeftAction_continuous H
  intro hOpen
  obtain ⟨D, hD, hLD⟩ := hL.exists_iInter_isSigma hr
  let I := {U : Set H.subgroup // U ∈ countableBasis H.subgroup ∧ U.Nonempty}
  letI : Countable I := ((countable_countableBasis H.subgroup).mono inter_subset_left).to_subtype
  have hB := isBasis_countableBasis H.subgroup
  have hBasis (V : Set H.subgroup) (hV : IsOpen V) (hne : V.Nonempty) :
      ∃ i : I, (i : Set H.subgroup) ⊆ V := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨U, hU, hxU, hUV⟩ := hB.exists_subset_of_mem_open hx hV
    exact ⟨⟨U, hU, x, hxU⟩, hUV⟩
  have hStar (n : ℕ) : VaughtTransforms.star (univ : Set H.subgroup) (D n) =
      ⋂ i : I, VaughtTransforms.delta (i : Set H.subgroup) (D n) := by
    apply VaughtTransforms.star_univ_eq_iInter_delta _ _
      (fun i ↦ ⟨hB.isOpen i.property.1, i.property.2⟩) hBasis
    intro x
    let : MeasurableSpace G := borel G
    let : BorelSpace G := ⟨rfl⟩
    let : MeasurableSpace H.subgroup := borel H.subgroup
    let : BorelSpace H.subgroup := ⟨rfl⟩
    exact ((continuous_id.smul continuous_const).measurable
      ((BorelHierarchy.IsSigma.measurable G (hD n)).compl)).baireMeasurableSet
  have hIsGδ : IsGδ (L.comap S.subgroup.subtype : Set S.subgroup) := by
    have eq : (L : Set G) = ⋂ n, ⋂ i : I, VaughtTransforms.delta (i : Set H.subgroup) (D n) := by
      calc
        (L : Set G) = VaughtTransforms.star (univ : Set H.subgroup) (L : Set G) :=
          (PolishSubgroup.star_univ_subgroup H L hHL).symm
        _ = ⋂ n, VaughtTransforms.star (univ : Set H.subgroup) (D n) := by
          nth_rw 1 [hLD]
          exact VaughtTransforms.star_iInter univ D
        _ = _ := iInter_congr hStar
    change IsGδ (S.subgroup.subtype ⁻¹' (L : Set G))
    simp only [eq, preimage_iInter]
    exact IsGδ.iInter (fun n ↦ IsGδ.iInter (fun i : I ↦ (hOpen i (D n) (hB.isOpen i.property.1) (hD n)).isGδ))
  obtain ⟨U, hU, he⟩ := isGδ_iff_eq_iInter_nat.mp hIsGδ
  change BorelHierarchy.IsSigma S.subgroup 2 (L.comap S.subgroup.subtype : Set S.subgroup)ᶜ
  refine BorelHierarchy.isSigma_two_iff_exists_closed.mpr ⟨fun n ↦ (U n)ᶜ,
    fun n ↦ (hU n).isClosed_compl, ?_⟩
  simpa only [compl_iInter] using congrArg (fun B : Set S.subgroup ↦ Bᶜ) he

end PolishGroup

end Papers.ComplexityPolishSubgroups20261115
