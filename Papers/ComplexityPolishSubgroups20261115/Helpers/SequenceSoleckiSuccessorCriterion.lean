module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceInteriorStagePointclass
public import Papers.ComplexityPolishSubgroups20261115.Helpers.Solecki

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Filter Topology BorelHierarchy
open scoped Ordinal

section FirstStage

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]

/-- Absorption of a multiplicative third-level subgroup implies containment
of the entire first Solecki stage, by the Baire category theorem. -/
theorem soleckiFirstPolishSubgroup_le_of_isPi_three (H : PolishSubgroup G)
    (P : Subgroup G) (hHP : H.subgroup ≤ P) (hP : IsPi G 3 (P : Set G)) :
    (soleckiFirstPolishSubgroup H).subgroup ≤ P := by
  let K := soleckiFirstPolishSubgroup H
  let _ : TopologicalSpace K.subgroup := K.topology
  let _ : IsTopologicalGroup K.subgroup := K.topologicalGroup
  let _ : PolishSpace K.subgroup := K.polish
  let Q : Subgroup K.subgroup := P.comap K.subgroup.subtype
  have hRes : (Q : Set K.subgroup) ∈ residual K.subgroup := by
    have hMeagre := soleckiFirstPolishSubgroup_absorption H (P : Set G) hP hHP
    change {x : K.subgroup | (x : G) ∈ (P : Set G)} ∈ residual K.subgroup
    simpa only [IsMeagre, compl_ofPred, not_not] using hMeagre
  obtain ⟨A, hAQ, hG, hD⟩ := mem_residual.mp hRes
  intro g hg
  let z : K.subgroup := ⟨g, hg⟩
  have hc : Continuous (z * ·) := continuous_const.mul continuous_id
  have hTrans := IsGδ.preimage hc hG
  have hDense := hD.preimage (isOpenMap_mul_left z)
  obtain ⟨x, hx, hzx⟩ := (hD.inter_of_Gδ hG hTrans hDense).nonempty
  have hy : (z * x) * x⁻¹ ∈ Q := Q.mul_mem (hAQ hzx) (Q.inv_mem (hAQ hx))
  have hz : z ∈ Q := by simpa only [mul_inv_cancel_right] using hy
  exact hz

/-- A candidate subgroup is contained in the first Solecki stage when the
source is dense there and each ambient closure contains an intrinsic identity
neighbourhood. Left and right translates are obtained by density. -/
theorem le_soleckiFirstPolishSubgroup_of_closure_neighborhoods
    (H K : PolishSubgroup G) (hHK : H.subgroup ≤ K.subgroup)
    (hDense : @Dense K.subgroup K.topology (range (PolishSubgroup.inclusion hHK)))
    (hNhds : ∀ V : Set H.subgroup, @IsOpen H.subgroup H.topology V →
      (1 : H.subgroup) ∈ V →
      {x : K.subgroup | (x : G) ∈ Solecki.ambientClosure H V} ∈
        @nhds K.subgroup K.topology 1) :
    K.subgroup ≤ (soleckiFirstPolishSubgroup H).subgroup := by
  let _ : TopologicalSpace K.subgroup := K.topology
  let _ : IsTopologicalGroup K.subgroup := K.topologicalGroup
  intro g hg
  rw [← SetLike.mem_coe, soleckiFirstPolishSubgroup_carrier]
  intro V hV hOne
  let z : K.subgroup := ⟨g, hg⟩
  let A : Set K.subgroup := {x : K.subgroup | (x : G) ∈ Solecki.ambientClosure H V}
  have hA : A ∈ 𝓝 (1 : K.subgroup) := hNhds V hV hOne
  have hLeft : (fun a : K.subgroup ↦ a⁻¹ * z) ⁻¹' A ∈ 𝓝 z := by
    have hc := (continuous_inv.mul (continuous_const : Continuous fun _ : K.subgroup ↦ z))
    apply hc.continuousAt
    change A ∈ 𝓝 (z⁻¹ * z)
    simpa only [inv_mul_cancel] using hA
  have hRight : (fun b : K.subgroup ↦ z * b⁻¹) ⁻¹' A ∈ 𝓝 z := by
    have hc := (continuous_const : Continuous fun _ : K.subgroup ↦ z).mul continuous_inv
    apply hc.continuousAt
    change A ∈ 𝓝 (z * z⁻¹)
    simpa only [mul_inv_cancel] using hA
  obtain ⟨_, ha, ⟨a, rfl⟩⟩ := mem_closure_iff_nhds.mp (hDense z) _ hLeft
  obtain ⟨_, hb, ⟨b, rfl⟩⟩ := mem_closure_iff_nhds.mp (hDense z) _ hRight
  exact ⟨a, b, ha, hb⟩

end FirstStage

namespace SequenceGroups.CofinalSystem

/-- The upper inclusion in the successor comparison for the literal tree
models. The source is represented as a Polish subgroup of the strict-before group. -/
theorem soleckiFirst_subgroup_le_stageComap {G : Type*} [NormedCommGroup G]
    [CompleteSpace G] [SecondCountableTopology G] (s : CofinalSystem)
    {α γ : CountableOrdinal}
    (H : PolishSubgroup (s.beforeProjectiveGroup (G := G) (α := α) (γ := γ)))
    (hH : H.subgroup ≤ (s.stageSubgroup (G := G) (α := α) γ.val).comap s.beforeProjection) :
    (soleckiFirstPolishSubgroup H).subgroup ≤
      (s.stageSubgroup (G := G) (α := α) γ.val).comap s.beforeProjection := by
  apply soleckiFirstPolishSubgroup_le_of_isPi_three H _ hH
  let Q : Subgroup (s.beforeProjectiveGroup (G := G) (α := α) (γ := γ)) :=
    (s.stageSubgroup (G := G) (α := α) γ.val).comap s.beforeProjection
  have heq :
      {x | x ∈ Q} =
      {x | s.beforeProjection x ∈ s.stageCarrier γ.val} := by
    ext x
    exact s.mem_stageSubgroup (s.beforeProjection x) γ.val
  change IsPi _ 3 {x | x ∈ Q}
  rw [heq]
  exact s.isPi_three_stageCarrier_in_beforeProjective

end SequenceGroups.CofinalSystem

end Papers.ComplexityPolishSubgroups20261115
