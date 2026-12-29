module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiSuccessorVaught

/-!
# Neighbourhoods of the identity in a successor stage

The topology of the next Solecki stage has, at the identity, the basis given by the closures
in the present stage of the neighbourhoods of the identity in the original subgroup.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]

/-- Closures, in one stage, of the neighbourhoods of the identity in the original subgroup
form a basis at the identity of the next stage. -/
theorem soleckiStage_succ_hasBasis_one (H : PolishSubgroup G) (a : CountableOrdinal)
    (hST : (soleckiStage H a.succ).subgroup ≤ (soleckiStage H a).subgroup) :
    (@nhds (soleckiStage H a.succ).subgroup (soleckiStage H a.succ).topology 1).HasBasis
      (fun W : Set H.subgroup ↦ @IsOpen H.subgroup H.topology W ∧ (1 : H.subgroup) ∈ W)
      (fun W ↦ {y | PolishSubgroup.inclusion hST y ∈
        @closure (soleckiStage H a).subgroup (soleckiStage H a).topology
          (PolishSubgroup.inclusion (soleckiStage_contains H a) '' W)}) := by
  let T := soleckiStage H a
  let S := soleckiStage H a.succ
  let : TopologicalSpace H.subgroup := H.topology
  let : TopologicalSpace T.subgroup := T.topology
  have : IsTopologicalGroup T.subgroup := T.topologicalGroup
  have : PolishSpace T.subgroup := T.polish
  let : TopologicalSpace S.subgroup := S.topology
  obtain ⟨Q, q, e, hq, he⟩ := soleckiSuccessorRangeHomeomorphs H a
  let K := soleckiFirstPolishSubgroup Q
  let : TopologicalSpace Q.subgroup := Q.topology
  let : TopologicalSpace K.subgroup := K.topology
  have hb := soleckiFirstPolishSubgroup_hasBasis Q (1 : K.subgroup)
  have he1 : e 1 = 1 := Subtype.ext (he 1)
  have hq1 : q 1 = 1 := Subtype.ext (hq 1)
  have hset (W : Set H.subgroup) : Solecki.translatedAmbientClosure Q (q ⁻¹' W)
      ((1 : K.subgroup) : T.subgroup) =
        closure (PolishSubgroup.inclusion (soleckiStage_contains H a) '' W) := by
    unfold Solecki.translatedAmbientClosure
    congr 1
    ext x
    constructor
    · rintro ⟨h, hh, rfl⟩
      refine ⟨q h, hh, Subtype.ext ?_⟩
      change (q h : G) = ((h : T.subgroup) : G) * 1
      rw [mul_one, hq]
    · rintro ⟨h, hh, rfl⟩
      refine ⟨q.symm h, by simpa only [mem_preimage, q.apply_symm_apply] using hh,
        Subtype.ext ?_⟩
      change (((q.symm h : Q.subgroup) : T.subgroup) : G) * 1 = (h : G)
      rw [mul_one, ← hq, q.apply_symm_apply]
  have hmem (W : Set H.subgroup) (y : K.subgroup) :
      (y : T.subgroup) ∈ Solecki.translatedAmbientClosure Q (q ⁻¹' W)
        ((1 : K.subgroup) : T.subgroup) ↔
      PolishSubgroup.inclusion hST (e y) ∈
        closure (PolishSubgroup.inclusion (soleckiStage_contains H a) '' W) := by
    rw [hset]
    have : PolishSubgroup.inclusion hST (e y) = (y : T.subgroup) := Subtype.ext (he y)
    rw [this]
  constructor
  intro t
  have ht : t ∈ 𝓝 (1 : S.subgroup) ↔ e ⁻¹' t ∈ 𝓝 (1 : K.subgroup) := by
    rw [← he1, ← e.map_nhds_eq, Filter.mem_map]
  rw [ht, hb.mem_iff]
  constructor
  · rintro ⟨W, ⟨hW, h1⟩, hWt⟩
    refine ⟨q.symm ⁻¹' W, ⟨hW.preimage q.symm.continuous, ?_⟩, ?_⟩
    · change q.symm 1 ∈ W
      rwa [← hq1, q.symm_apply_apply]
    · intro y hy
      obtain ⟨z, rfl⟩ := e.surjective y
      apply hWt
      have h := (hmem _ z).mpr hy
      rwa [← preimage_comp, show q.symm ∘ q = id from funext q.symm_apply_apply,
        preimage_id] at h
  · rintro ⟨W, ⟨hW, h1⟩, hWt⟩
    refine ⟨q ⁻¹' W, ⟨hW.preimage q.continuous, by simpa only [mem_preimage, hq1] using h1⟩, ?_⟩
    intro y hy
    exact hWt ((hmem W y).mp hy)

end Papers.ComplexityPolishSubgroups20261115
