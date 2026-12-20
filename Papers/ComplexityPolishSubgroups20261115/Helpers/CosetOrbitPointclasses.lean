module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.CosetOrbitAction
public import Papers.ComplexityPolishSubgroups20261115.Helpers.PolishSubgroupLemmas
public import Papers.ComplexityPolishSubgroups20261115.Foundations.BorelSecondLevel
public import Papers.ComplexityPolishSubgroups20261115.Foundations.GDeltaSubgroup

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115.CosetComplexity

open Set TopologicalSpace BorelHierarchy PotentialOrbitComplexity
open scoped Ordinal

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]

omit [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G] in
theorem orbitRelation_rightCosetAction (H : Subgroup G) :
    letI := rightCosetAction H.subtype
    orbitRelation (G := H) (X := G) = relation H := by
  let _ := rightCosetAction H.subtype
  ext p
  change p.2 ∈ MulAction.orbit H p.1 ↔ p ∈ relation H
  rw [MulAction.mem_orbit_iff]
  simpa only [H.range_subtype] using rightCosetAction_orbit_iff H.subtype p.1 p.2

omit [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G] in
theorem preimage_mul_rightCosetOrbit (H : Subgroup G) (x : G) :
    letI := rightCosetAction H.subtype
    (fun h ↦ x * h) ⁻¹' MulAction.orbit H x = (H : Set G) := by
  let _ := rightCosetAction H.subtype
  ext h
  change (x, x * h) ∈ orbitRelation (G := H) (X := G) ↔ h ∈ H
  rw [orbitRelation_rightCosetAction]
  exact relation_mul_right_iff H x h

theorem isPi_subgroup_of_potentialPi (H : PolishSubgroup G) (α : CountableOrdinal)
    (hα : 2 ≤ α.val) (hPotential : PotentialComplexity.Pi α.val (relation H.subgroup)) :
    IsPi G α.val (H.subgroup : Set G) := by
  let _ : TopologicalSpace H.subgroup := H.topology
  let _ : PolishSpace H.subgroup := H.polish
  let _ : IsTopologicalGroup H.subgroup := H.topologicalGroup
  let _ := rightCosetAction H.subgroup.subtype
  let _ : ContinuousSMul H.subgroup G :=
    ⟨continuous_rightCosetAction_smul H.subgroup.subtype H.continuous_inclusion⟩
  rw [← orbitRelation_rightCosetAction] at hPotential
  obtain ⟨x, hx⟩ := (dense_of_mem_residual (residual_isPi_orbit α hα hPotential)).nonempty
  change IsPi G α.val (MulAction.orbit H.subgroup x) at hx
  rw [← preimage_mul_rightCosetOrbit H.subgroup x]
  exact hx.preimage (continuous_const.mul continuous_id : Continuous (fun h : G ↦ x * h))

theorem isSigma_subgroup_of_potentialSigma (H : PolishSubgroup G) (α : CountableOrdinal)
    (hα : 3 ≤ α.val) (hPotential : PotentialComplexity.Sigma α.val (relation H.subgroup)) :
    IsSigma G α.val (H.subgroup : Set G) := by
  let _ : TopologicalSpace H.subgroup := H.topology
  let _ : PolishSpace H.subgroup := H.polish
  let _ : IsTopologicalGroup H.subgroup := H.topologicalGroup
  let _ := rightCosetAction H.subgroup.subtype
  let _ : ContinuousSMul H.subgroup G :=
    ⟨continuous_rightCosetAction_smul H.subgroup.subtype H.continuous_inclusion⟩
  rw [← orbitRelation_rightCosetAction] at hPotential
  obtain ⟨x, hx⟩ := (dense_of_mem_residual (residual_isSigma_orbit α hα hPotential)).nonempty
  change IsSigma G α.val (MulAction.orbit H.subgroup x) at hx
  rw [← preimage_mul_rightCosetOrbit H.subgroup x]
  exact hx.preimage (continuous_const.mul continuous_id : Continuous (fun h : G ↦ x * h))

theorem isDifferencePi_subgroup_of_potentialDifferencePi (H : PolishSubgroup G)
    (α : CountableOrdinal) (hα : 2 ≤ α.val)
    (hPotential : PotentialComplexity.DifferencePi α.val (relation H.subgroup)) :
    IsDifferencePi G α.val (H.subgroup : Set G) := by
  let _ : TopologicalSpace H.subgroup := H.topology
  let _ : PolishSpace H.subgroup := H.polish
  let _ : IsTopologicalGroup H.subgroup := H.topologicalGroup
  let _ := rightCosetAction H.subgroup.subtype
  let _ : ContinuousSMul H.subgroup G :=
    ⟨continuous_rightCosetAction_smul H.subgroup.subtype H.continuous_inclusion⟩
  rw [← orbitRelation_rightCosetAction] at hPotential
  obtain ⟨x, hx⟩ := (dense_of_mem_residual (residual_isDifferencePi_orbit α hα hPotential)).nonempty
  change IsDifferencePi G α.val (MulAction.orbit H.subgroup x) at hx
  rw [← preimage_mul_rightCosetOrbit H.subgroup x]
  exact hx.preimage (continuous_const.mul continuous_id : Continuous (fun h : G ↦ x * h))

theorem isGδ_of_isPi_two {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsPi X 2 S) : IsGδ S := by
  obtain ⟨F, hF, hEq⟩ := isSigma_two_iff_exists_closed.mp hS
  have he : S = ⋂ n, (F n)ᶜ := by
    rw [← compl_iUnion, ← hEq, compl_compl]
  rw [he]
  exact IsGδ.iInter (fun n ↦ (hF n).isOpen_compl.isGδ)

theorem potentialPiTwo_iff_isClosed (H : PolishSubgroup G) :
    PotentialComplexity.Pi 2 (relation H.subgroup) ↔ IsClosed (H.subgroup : Set G) := by
  constructor
  · intro h
    have hc : (2 : Ordinal.{0}) < ω₁ := by
      exact (Ordinal.natCast_lt_omega0 2).trans Ordinal.omega0_lt_omega_one
    exact isClosed_subgroup_of_isGδ H.subgroup
      (isGδ_of_isPi_two (isPi_subgroup_of_potentialPi H ⟨2, hc⟩ le_rfl h))
  · intro h
    let := upgradeIsCompletelyMetrizable G
    exact potentialPi_of_isPi H.subgroup 2 (isPi_two_of_isGδ h.isGδ)

end Papers.ComplexityPolishSubgroups20261115.CosetComplexity
