module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.BaireSubgroupOpen
public import Papers.ComplexityPolishSubgroups20261115.Foundations.BaireMeasurableMap
public import Papers.ComplexityPolishSubgroups20261115.Foundations.CosetPointclasses
public import Mathlib.Topology.Baire.CompleteMetrizable

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115.CosetComplexity

open Set BorelHierarchy
open scoped Function

variable {G : Type*} [Group G] [tG : TopologicalSpace G]
  [IsTopologicalGroup G] [PolishSpace G]

theorem countable_quotient_of_potentialOpen (H : Subgroup G)
    (hPotential : PotentialComplexity.Sigma 1 (relation H)) : Countable (G ⧸ H) := by
  obtain ⟨t, hPolish, _, hRelation⟩ := hPotential
  let _ : TopologicalSpace G := t
  let _ : PolishSpace G := hPolish
  let classes (q : G ⧸ H) : Set G := {y | q.out⁻¹ * y ∈ H}
  have hOpen : IsOpen (relation H) := (isSigma_one_iff (G × G)).mp hRelation
  refine Pairwise.countable_of_isOpen_disjoint (s := classes) ?_ ?_ (fun q ↦ ⟨q.out, by simp [classes]⟩)
  · intro q r hqr
    refine disjoint_left.mpr fun y hyq hyr ↦ hqr ?_
    have hRelated : QuotientGroup.leftRel H q.out r.out := by
      apply QuotientGroup.leftRel_apply.mpr
      change q.out⁻¹ * y ∈ H at hyq
      change r.out⁻¹ * y ∈ H at hyr
      simpa only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] using H.mul_mem hyq (H.inv_mem hyr)
    exact q.out_eq.symm.trans ((Quotient.sound hRelated).trans r.out_eq)
  · intro q
    exact hOpen.preimage (continuous_const.prodMk continuous_id : Continuous (fun y : G ↦ (q.out, y)))

theorem potentialOpen_iff_isOpen (H : Subgroup G)
    (hBaire : BaireMeasurableSet (H : Set G)) :
    PotentialComplexity.Sigma 1 (relation H) ↔ IsOpen (H : Set G) := by
  constructor
  · intro h
    let := countable_quotient_of_potentialOpen H h
    exact isOpen_subgroup_of_baireMeasurable_countable_quotient H hBaire
  · intro h
    exact ⟨tG, inferInstance, rfl,
      (isSigma_relation_iff H 1).mpr ((isSigma_one_iff G).mpr h)⟩

end Papers.ComplexityPolishSubgroups20261115.CosetComplexity
