module

public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Baire.BaireMeasurable
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.GroupTheory.Coset.Defs

/-!
# The subgroup form of Pettis's category argument

The manuscript's potential-open implication uses a nonmeagre Borel subgroup being open.
The proof uses residual equality with an open set and translates of residual sets.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Filter Topology TopologicalSpace

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [BaireSpace G]

/-- A subgroup of countable index cannot be meagre in a Baire group. -/
theorem not_isMeagre_subgroup_of_countable_quotient (H : Subgroup G)
    [Countable (G ⧸ H)] : ¬IsMeagre (H : Set G) := by
  intro hMeagre
  have hUnion : (⋃ q : G ⧸ H, {x : G | q.out⁻¹ * x ∈ H}) = univ := by
    ext x
    simp only [mem_iUnion, mem_ofPred_eq, mem_univ, iff_true]
    let q : G ⧸ H := Quotient.mk (QuotientGroup.leftRel H) x
    have hRel : QuotientGroup.leftRel H q.out x := Quotient.exact q.out_eq
    exact ⟨q, QuotientGroup.leftRel_apply.mp hRel⟩
  have hAll : IsMeagre (⋃ q : G ⧸ H, {x : G | q.out⁻¹ * x ∈ H}) := by
    apply isMeagre_iUnion
    intro q
    exact hMeagre.preimage_of_isOpenMap (continuous_const.mul continuous_id)
      (isOpenMap_mul_left q.out⁻¹)
  rw [hUnion] at hAll
  exact not_isMeagre_of_isOpen isOpen_univ ⟨1, mem_univ 1⟩ hAll

/-- A Baire-measurable nonmeagre subgroup of a Baire topological group is open. -/
theorem isOpen_subgroup_of_baireMeasurable_not_isMeagre (H : Subgroup G)
    (hBaire : BaireMeasurableSet (H : Set G)) (hNonmeagre : ¬IsMeagre (H : Set G)) :
    IsOpen (H : Set G) := by
  obtain ⟨U, hU, hEq⟩ := hBaire.residualEq_isOpen
  have hR : {x : G | x ∈ H ↔ x ∈ U} ∈ residual G :=
    hEq.mono fun x hx ↦ iff_of_eq hx
  have hUNe : U.Nonempty := by
    by_contra h
    have hEmpty := not_nonempty_iff_eq_empty.mp h
    apply hNonmeagre
    change (H : Set G)ᶜ ∈ residual G
    filter_upwards [hR] with x hx
    intro hxH
    have hxU := hx.mp hxH
    simpa only [hEmpty, mem_empty_iff_false] using hxU
  obtain ⟨u, hu⟩ := hUNe
  let V : Set G := {g | g * u ∈ U}
  have hVOpen : IsOpen V := hU.preimage (continuous_id.mul continuous_const)
  have hVOne : (1 : G) ∈ V := by simpa only [V, mem_ofPred_eq, one_mul] using hu
  have hVSub : V ⊆ (H : Set G) := by
    intro g hg
    have hTranslate := (tendsto_residual_of_isOpenMap
      (continuous_const.mul continuous_id) (isOpenMap_mul_left g⁻¹)) hR
    have hBoth := inter_mem hR hTranslate
    let O : Set G := U ∩ (fun x : G ↦ g⁻¹ * x) ⁻¹' U
    have hOOpen : IsOpen O := hU.inter (hU.preimage (continuous_const.mul continuous_id))
    have hONe : O.Nonempty := by
      refine ⟨g * u, hg, ?_⟩
      simpa only [mem_preimage, inv_mul_cancel_left] using hu
    obtain ⟨x, hxO, hxR⟩ := (dense_of_mem_residual hBoth).inter_open_nonempty O hOOpen hONe
    have hxH : x ∈ H := hxR.1.mpr hxO.1
    have hgxH : g⁻¹ * x ∈ H := hxR.2.mpr hxO.2
    change g ∈ H
    simpa only [mul_inv_rev, inv_inv, mul_inv_cancel_left] using
      H.mul_mem hxH (H.inv_mem hgxH)
  exact H.isOpen_of_mem_nhds (mem_of_superset (hVOpen.mem_nhds hVOne) hVSub)

/-- The needed source consequence combines genuine countable cosets and the category proof. -/
theorem isOpen_subgroup_of_baireMeasurable_countable_quotient (H : Subgroup G)
    [Countable (G ⧸ H)] (hBaire : BaireMeasurableSet (H : Set G)) :
    IsOpen (H : Set G) :=
  isOpen_subgroup_of_baireMeasurable_not_isMeagre H hBaire
    (not_isMeagre_subgroup_of_countable_quotient H)

set_option pp.explicit true in
#check @isOpen_subgroup_of_baireMeasurable_not_isMeagre
#print axioms not_isMeagre_subgroup_of_countable_quotient
#print axioms isOpen_subgroup_of_baireMeasurable_not_isMeagre
#print axioms isOpen_subgroup_of_baireMeasurable_countable_quotient

end Papers.ComplexityPolishSubgroups20261115
