module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.BorelClosedNeighborhoodTrace
public import Papers.ComplexityPolishSubgroups20261115.Foundations.BorelSuccessorTrace
public import Papers.ComplexityPolishSubgroups20261115.Helpers.Solecki

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Filter Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]

/-- The published first-stage neighborhoods yield Fσ traces for intrinsic open sets. -/
theorem soleckiFirst_openHasTrace (H : PolishSubgroup G) :
    let K := soleckiFirstPolishSubgroup H
    @BorelHierarchy.OpenHasTrace K.subgroup G K.topology inferInstance K.subgroup.subtype 2 := by
  let K := soleckiFirstPolishSubgroup H
  let : TopologicalSpace K.subgroup := K.topology
  let : PolishSpace K.subgroup := K.polish
  change BorelHierarchy.OpenHasTrace (K.subgroup.subtype : K.subgroup → G) 2
  intro U hU
  apply BorelHierarchy.exists_isSigma_two_preimage_of_closed_neighborhoods
  intro x hx
  obtain ⟨W, hW, hSub⟩ := (soleckiFirstPolishSubgroup_hasBasis H x).mem_iff.mp (hU.mem_nhds hx)
  refine ⟨Solecki.translatedAmbientClosure H W (x : G), isClosed_closure, ?_, hSub⟩
  exact (soleckiFirstPolishSubgroup_hasBasis H x).mem_iff.mpr ⟨W, hW, subset_rfl⟩

/-- The two pointclass facts in the preceding-stage topology use the actual first-stage
subgroup. Transport along the range homeomorphism preserves its intrinsic open traces. -/
theorem soleckiFirst_relative_ranks_of_range_homeomorph (T S : PolishSubgroup G)
    (Hprev : @PolishSubgroup T.subgroup _ T.topology T.topologicalGroup T.polish)
    (hST : S.subgroup ≤ T.subgroup) :
    letI : TopologicalSpace T.subgroup := T.topology
    letI : IsTopologicalGroup T.subgroup := T.topologicalGroup
    letI : PolishSpace T.subgroup := T.polish
    let K := soleckiFirstPolishSubgroup Hprev
    letI : TopologicalSpace K.subgroup := K.topology
    letI : TopologicalSpace S.subgroup := S.topology
    ∀ e : K.subgroup ≃ₜ S.subgroup,
      (∀ x : K.subgroup, (e x : G) = ((x : T.subgroup) : G)) →
      BorelHierarchy.IsPi T.subgroup 3 (T.subgroup.subtype ⁻¹' (S.subgroup : Set G)) ∧
        BorelHierarchy.OpenHasTrace
          (PolishSubgroup.inclusion hST : S.subgroup → T.subgroup) 2 := by
  let : TopologicalSpace T.subgroup := T.topology
  let : IsTopologicalGroup T.subgroup := T.topologicalGroup
  let : PolishSpace T.subgroup := T.polish
  let K := soleckiFirstPolishSubgroup Hprev
  let : TopologicalSpace K.subgroup := K.topology
  let : TopologicalSpace S.subgroup := S.topology
  dsimp only
  intro e he
  constructor
  · have hCarrier : T.subgroup.subtype ⁻¹' (S.subgroup : Set G) = (K.subgroup : Set T.subgroup) := by
      ext x
      constructor
      · intro hx
        let y : S.subgroup := ⟨(x : G), hx⟩
        have hxy : ((e.symm y : K.subgroup) : T.subgroup) = x := by
          apply Subtype.ext
          simpa only [e.apply_symm_apply] using (he (e.symm y)).symm
        rw [← hxy]
        exact (e.symm y).property
      · intro hx
        have h := he (⟨x, hx⟩ : K.subgroup)
        change (x : G) ∈ S.subgroup
        rw [← h]
        exact (e (⟨x, hx⟩ : K.subgroup)).property
    rw [hCarrier]
    exact soleckiFirstPolishSubgroup_isPi3 Hprev
  · intro U hU
    obtain ⟨C, hC, heC⟩ := soleckiFirst_openHasTrace Hprev (e ⁻¹' U) (hU.preimage e.continuous)
    refine ⟨C, hC, ?_⟩
    apply e.surjective.preimage_injective
    rw [← heC]
    ext x
    change (PolishSubgroup.inclusion hST (e x) : T.subgroup) ∈ C ↔ (x : T.subgroup) ∈ C
    have hx : (PolishSubgroup.inclusion hST (e x) : T.subgroup) = (x : T.subgroup) :=
      Subtype.ext (he x)
    rw [hx]

end Papers.ComplexityPolishSubgroups20261115
