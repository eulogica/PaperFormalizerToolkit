module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.CosetOrbitPointclasses
public import Papers.ComplexityPolishSubgroups20261115.Helpers.CosetOpenCriterion
public import Papers.ComplexityPolishSubgroups20261115.Foundations.CosetSigmaTwoCriterion

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115.CosetComplexity

open Set TopologicalSpace BorelHierarchy
open scoped Ordinal

variable {G : Type*} [Group G] [tG : TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]

theorem potentialPiOne_iff_isClosed (H : PolishSubgroup G) :
    PotentialComplexity.Pi 1 (relation H.subgroup) ↔ IsClosed (H.subgroup : Set G) := by
  constructor
  · rintro ⟨t, hPolish, hBorel, hRel⟩
    let _ : TopologicalSpace G := tG
    apply (potentialPiTwo_iff_isClosed H).mp
    refine ⟨t, hPolish, hBorel, ?_⟩
    let _ : TopologicalSpace G := t
    let _ : PolishSpace G := hPolish
    let := upgradeIsCompletelyMetrizable G
    exact isPi_two_of_isGδ ((isPi_one_iff (G × G)).mp hRel).isGδ
  · intro h
    exact potentialPi_of_isPi H.subgroup 1 ((isPi_one_iff G).mpr h)

theorem potentialDifferencePiOne_iff_isClosed (H : PolishSubgroup G) :
    PotentialComplexity.DifferencePi 1 (relation H.subgroup) ↔ IsClosed (H.subgroup : Set G) := by
  constructor
  · rintro ⟨t, hPolish, hBorel, B, C, hB, hC, hEq⟩
    let _ : TopologicalSpace G := tG
    apply (potentialPiTwo_iff_isClosed H).mp
    refine ⟨t, hPolish, hBorel, ?_⟩
    let _ : TopologicalSpace G := t
    let _ : PolishSpace G := hPolish
    let := upgradeIsCompletelyMetrizable G
    rw [hEq, sdiff_eq]
    exact isPi_two_of_isGδ (((isPi_one_iff (G × G)).mp hB).isGδ.inter
      ((isPi_one_iff (G × G)).mp hC).isOpen_compl.isGδ)
  · intro h
    exact potentialDifferencePi_of_isDifferencePi H.subgroup 1
      ⟨H.subgroup, ∅, (isPi_one_iff G).mpr h, (isPi_one_iff G).mpr isClosed_empty,
        sdiff_empty.symm⟩

theorem potentialSigma_iff_isSigma (H : PolishSubgroup G) (α : CountableOrdinal)
    (hα : 1 ≤ α.val) :
    PotentialComplexity.Sigma α.val (relation H.subgroup) ↔ IsSigma G α.val (H.subgroup : Set G) := by
  by_cases hOne : α.val = 1
  · rw [hOne, isSigma_one_iff]
    let _ : MeasurableSpace G := borel G
    let _ : BorelSpace G := ⟨rfl⟩
    exact potentialOpen_iff_isOpen H.subgroup H.borel_carrier.baireMeasurableSet
  by_cases hTwo : α.val = 2
  · rw [hTwo]
    exact potentialSigma_two_iff_isSigma_two H.subgroup H.borel_carrier
  have h2 : 2 ≤ α.val := by
    simpa only [one_add_one_eq_two] using
      Order.add_one_le_of_lt (lt_of_le_of_ne hα (fun h ↦ hOne h.symm))
  have h3 : 3 ≤ α.val := by
    have h23 : (2 : Ordinal.{0}) + 1 = 3 := by norm_num
    simpa only [h23] using Order.add_one_le_of_lt (lt_of_le_of_ne h2 (fun h ↦ hTwo h.symm))
  exact ⟨isSigma_subgroup_of_potentialSigma H α h3, potentialSigma_of_isSigma H.subgroup α.val⟩

theorem potentialPi_iff_isPi (H : PolishSubgroup G) (α : CountableOrdinal)
    (hα : 1 ≤ α.val) :
    PotentialComplexity.Pi α.val (relation H.subgroup) ↔ IsPi G α.val (H.subgroup : Set G) := by
  by_cases hOne : α.val = 1
  · rw [hOne, isPi_one_iff]
    exact potentialPiOne_iff_isClosed H
  have h2 : 2 ≤ α.val := by
    simpa only [one_add_one_eq_two] using
      Order.add_one_le_of_lt (lt_of_le_of_ne hα (fun h ↦ hOne h.symm))
  exact ⟨isPi_subgroup_of_potentialPi H α h2, potentialPi_of_isPi H.subgroup α.val⟩

theorem potentialDifferencePi_iff_isDifferencePi (H : PolishSubgroup G) (α : CountableOrdinal)
    (hα : 1 ≤ α.val) :
    PotentialComplexity.DifferencePi α.val (relation H.subgroup) ↔
      IsDifferencePi G α.val (H.subgroup : Set G) := by
  by_cases hOne : α.val = 1
  · rw [hOne]
    constructor
    · intro h
      exact ⟨H.subgroup, ∅, (isPi_one_iff G).mpr ((potentialDifferencePiOne_iff_isClosed H).mp h),
        (isPi_one_iff G).mpr isClosed_empty, sdiff_empty.symm⟩
    · exact potentialDifferencePi_of_isDifferencePi H.subgroup 1
  have h2 : 2 ≤ α.val := by
    simpa only [one_add_one_eq_two] using
      Order.add_one_le_of_lt (lt_of_le_of_ne hα (fun h ↦ hOne h.symm))
  exact ⟨isDifferencePi_subgroup_of_potentialDifferencePi H α h2,
    potentialDifferencePi_of_isDifferencePi H.subgroup α.val⟩

end Papers.ComplexityPolishSubgroups20261115.CosetComplexity
