module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.BaireSubgroupOpen
public import Papers.ComplexityPolishSubgroups20261115.Foundations.IntrinsicContinuity

/-!
# Automatic continuity of Baire measurable homomorphisms

Kechris, Classical Descriptive Set Theory (Springer, 1995), Theorem 9.10, p. 61, with its proof
from Pettis's theorem (Theorem 9.9), and the continuity of the inclusions between intrinsic
Polish subgroups, which follows from it.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Filter Topology TopologicalSpace
open scoped Pointwise

universe u v

/-- Pettis's theorem: if [a set in a Baire topological group](hyp:A) [has the property of
Baire](hyp:hBaire) and [is not meagre](hyp:hNonmeagre), then [the quotients of its elements
form a neighbourhood of the identity](goal). -/
theorem mul_inv_mem_nhds_one_of_baireMeasurable {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [BaireSpace G] {A : Set G} (hBaire : BaireMeasurableSet A)
    (hNonmeagre : ¬IsMeagre A) : A * A⁻¹ ∈ 𝓝 (1 : G) := by
  obtain ⟨U, hU, hEq⟩ := hBaire.residualEq_isOpen
  have hR : {x : G | x ∈ A ↔ x ∈ U} ∈ residual G := hEq.mono fun x hx ↦ iff_of_eq hx
  have hUne : U.Nonempty := by
    by_contra h
    refine hNonmeagre (mem_of_superset hR fun x hx hxA ↦ ?_)
    simpa [not_nonempty_iff_eq_empty.mp h] using hx.mp hxA
  obtain ⟨u, hu⟩ := hUne
  have hV : {g : G | g * u ∈ U} ∈ 𝓝 (1 : G) :=
    (hU.preimage (continuous_id.mul continuous_const)).mem_nhds (by simpa using hu)
  filter_upwards [hV] with g hg
  have hBoth := inter_mem hR ((tendsto_residual_of_isOpenMap
    (continuous_const.mul continuous_id) (isOpenMap_mul_left g⁻¹)) hR)
  obtain ⟨x, hxO, hxR⟩ := (dense_of_mem_residual hBoth).inter_open_nonempty
    (U ∩ (fun x : G ↦ g⁻¹ * x) ⁻¹' U)
    (hU.inter (hU.preimage (continuous_const.mul continuous_id)))
    ⟨g * u, hg, by simpa using hu⟩
  exact mem_mul.mpr ⟨x, hxR.1.mpr hxO.1, (g⁻¹ * x)⁻¹, inv_mem_inv.mpr (hxR.2.mpr hxO.2), by simp⟩

namespace Literature

/-- Kechris 1995, Theorem 9.10, p. 61: [a homomorphism](hyp:f) from a Baire topological group to
a separable topological group that is [Baire measurable](hyp:hf) [is continuous](goal). -/
theorem kechrisAutomaticContinuity (G : Type u) (H : Type v) [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
    [BaireSpace G] [SeparableSpace H] (f : G →* H) (hf : BaireMeasurableMap f) :
    Continuous f := by
  refine continuous_of_continuousAt_one f ?_
  rw [ContinuousAt, map_one]
  intro W hW
  obtain ⟨V, hVO, hV1, hVW⟩ := exists_open_nhds_one_split hW
  -- a symmetric open neighbourhood whose square lies in `W`
  let S : Set H := V ∩ V⁻¹
  have hSO : IsOpen S := hVO.inter hVO.inv
  have hS1 : (1 : H) ∈ S := ⟨hV1, by simpa using hV1⟩
  -- countably many right translates of `S` cover `H`, so one of their preimages is not meagre
  let d := denseSeq H
  have hCover : (⋃ n, f ⁻¹' ((fun y ↦ y * (d n)⁻¹) ⁻¹' S)) = univ := by
    refine eq_univ_of_forall fun g ↦ mem_iUnion.mpr ?_
    obtain ⟨y, hy, n, rfl⟩ := (denseRange_denseSeq H).inter_open_nonempty
      ((fun y ↦ f g * y⁻¹) ⁻¹' S) (hSO.preimage (continuous_const.mul continuous_inv))
      ⟨f g, by simpa using hS1⟩
    exact ⟨n, hy⟩
  obtain ⟨n, hn⟩ : ∃ n, ¬IsMeagre (f ⁻¹' ((fun y ↦ y * (d n)⁻¹) ⁻¹' S)) := by
    by_contra! h
    have hAll := isMeagre_iUnion h
    rw [hCover] at hAll
    exact not_isMeagre_of_isOpen isOpen_univ ⟨1, mem_univ 1⟩ hAll
  have hB : BaireMeasurableSet (f ⁻¹' ((fun y ↦ y * (d n)⁻¹) ⁻¹' S)) :=
    hf _ (hSO.preimage (continuous_id.mul continuous_const))
  rw [mem_map]
  refine mem_of_superset (mul_inv_mem_nhds_one_of_baireMeasurable hB hn) fun g hg ↦ ?_
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul.mp hg
  have ha' : f a * (d n)⁻¹ ∈ V := ha.1
  have hb' : f b⁻¹ * (d n)⁻¹ ∈ V⁻¹ := (show f b⁻¹ * (d n)⁻¹ ∈ S from hb).2
  have := hVW _ ha' _ (by simpa using hb')
  simpa [mul_assoc] using this

end Literature

namespace PolishSubgroup

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]

/-- The actual intrinsic-to-ambient inclusion is continuous, by automatic continuity. -/
-- @node: helper:intrinsic-inclusion-continuous
theorem continuous_inclusion (H : PolishSubgroup G) :
    @Continuous H.subgroup G H.topology inferInstance (fun x ↦ (x : G)) :=
  continuous_inclusion_of_automaticContinuity Literature.kechrisAutomaticContinuity H

/-- Every actual inclusion between intrinsic Polish subgroups is continuous. -/
-- @node: helper:intrinsic-subgroup-inclusion-continuous
theorem continuous_subgroup_inclusion {H K : PolishSubgroup G} (h : H.subgroup ≤ K.subgroup) :
    @Continuous H.subgroup K.subgroup H.topology K.topology (inclusion h) :=
  continuous_subgroup_inclusion_of_automaticContinuity Literature.kechrisAutomaticContinuity h

end PolishSubgroup

#check PolishSubgroup.continuous_inclusion
#check PolishSubgroup.continuous_subgroup_inclusion
#print axioms Literature.kechrisAutomaticContinuity
#print axioms PolishSubgroup.continuous_inclusion
#print axioms PolishSubgroup.continuous_subgroup_inclusion

end Papers.ComplexityPolishSubgroups20261115
