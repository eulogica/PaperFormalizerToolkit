module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.Solecki
public import Papers.ComplexityPolishSubgroups20261115.Foundations.BorelSecondLevel
public import Papers.ComplexityPolishSubgroups20261115.Foundations.GDeltaSubgroup

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Topology

/-- The second multiplicative Borel class is the class of G-delta sets. -/
theorem BorelHierarchy.isGδ_of_isPi_two {Y : Type*} [TopologicalSpace Y] {T : Set Y}
    (hT : BorelHierarchy.IsPi Y 2 T) : IsGδ T := by
  change BorelHierarchy.IsSigma Y 2 Tᶜ at hT
  obtain ⟨F, hF, heq⟩ := BorelHierarchy.isSigma_two_iff_exists_closed.mp hT
  have hTC : T = ⋂ n, (F n)ᶜ := by
    simpa [compl_iUnion] using congrArg (fun K : Set Y ↦ Kᶜ) heq
  exact isGδ_iff_eq_iInter_nat.mpr ⟨fun n ↦ (F n)ᶜ, fun n ↦ (hF n).isOpen_compl, hTC⟩

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]

/-- A subgroup containing the source and relatively Pi₂ in the intrinsic topology of a
Solecki stage contains the whole stage. The ambient-to-relative pointclass bound is separate. -/
theorem soleckiStage_le_of_relative_isPi_two (H : PolishSubgroup G) (a : CountableOrdinal)
    (L : Subgroup G) (hHL : H.subgroup ≤ L)
    (hRel : @BorelHierarchy.IsPi (soleckiStage H a).subgroup (soleckiStage H a).topology 2
      (L.comap (soleckiStage H a).subgroup.subtype : Set (soleckiStage H a).subgroup)) :
    (soleckiStage H a).subgroup ≤ L := by
  let D := soleckiCarrierStage H a
  let S := soleckiStage H a
  letI : TopologicalSpace S.subgroup := S.topology
  letI : IsTopologicalGroup S.subgroup := S.topologicalGroup
  letI : PolishSpace S.subgroup := S.polish
  let T := L.comap S.subgroup.subtype
  have hT : IsGδ (T : Set S.subgroup) := BorelHierarchy.isGδ_of_isPi_two hRel
  have hd : Dense (T : Set S.subgroup) := by
    apply (soleckiStage_sourceDense H a).mono
    rintro _ ⟨y, rfl⟩
    change (D.sourceMap y : G) ∈ L
    have hEq := congrArg (fun f : H.subgroup →* G ↦ f y) D.sourceMap_to_ambient
    change (D.sourceMap y : G) = (y : G) at hEq
    rw [hEq]
    exact hHL y.property
  have ht : T = ⊤ := subgroup_eq_top_of_dense_isGδ T hT hd
  intro x hx
  have hxT : (⟨x, hx⟩ : S.subgroup) ∈ T := by rw [ht]; exact Subgroup.mem_top _
  exact hxT

end Papers.ComplexityPolishSubgroups20261115
