module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiCharacterization
public import Papers.ComplexityPolishSubgroups20261115.Foundations.PolishEmbeddingGDelta
public import Mathlib.Topology.Algebra.Group.Pointwise

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Filter Topology TopologicalSpace
open scoped Ordinal Pointwise

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]

/-- The source has additive traces of degree at most `a` for all intrinsically open sets. -/
def sourceHasOpenTrace (H : PolishSubgroup G) (a : CountableOrdinal) : Prop :=
  @BorelHierarchy.OpenHasTrace H.subgroup G H.topology inferInstance H.subgroup.subtype (1 + a.val)

/-- If the original subgroup has the open trace bound at `a`, its inclusion into the
actual stage induces the original topology, hence its dense range is the whole stage. -/
theorem soleckiStage_eq_of_sourceHasOpenTrace (H : PolishSubgroup G) (a : CountableOrdinal)
    (hTrace : sourceHasOpenTrace H a) : soleckiStage H a = H := by
  let S := soleckiStage H a
  let : TopologicalSpace H.subgroup := H.topology
  let : TopologicalSpace S.subgroup := S.topology
  let : IsTopologicalGroup H.subgroup := H.topologicalGroup
  let : IsTopologicalGroup S.subgroup := S.topologicalGroup
  let : PolishSpace H.subgroup := H.polish
  let : PolishSpace S.subgroup := S.polish
  let : MulAction H.subgroup G := H.intrinsicLeftAction
  let hInc := soleckiStage_contains H a
  let i : H.subgroup →* S.subgroup := PolishSubgroup.inclusion hInc
  have hiCont : Continuous (i : H.subgroup → S.subgroup) :=
    PolishSubgroup.continuous_subgroup_inclusion hInc
  have hiDense : DenseRange (i : H.subgroup → S.subgroup) := by
    have hiEq : (i : H.subgroup → S.subgroup) = (soleckiCarrierStage H a).sourceMap := by
      funext z
      apply Subtype.ext
      have h := congrArg (fun f : H.subgroup →* G ↦ f z)
        (soleckiCarrierStage H a).sourceMap_to_ambient
      exact h.symm
    rw [hiEq]
    exact soleckiStage_sourceDense H a
  have hiInduces : IsInducing (i : H.subgroup → S.subgroup) := by
    refine IsTopologicalGroup.isInducing_iff_nhds_one.mpr (le_antisymm ?_ ?_)
    · simpa only [map_one] using (hiCont.tendsto (1 : H.subgroup)).le_comap
    intro U hU
    obtain ⟨W, hW, hW1, hWW⟩ := exists_open_nhds_one_mul_subset hU
    let V : Set H.subgroup := W ∩ (fun x : H.subgroup ↦ x⁻¹) ⁻¹' W
    have hV : IsOpen V := hW.inter (hW.preimage continuous_inv)
    have hV1 : (1 : H.subgroup) ∈ V :=
      ⟨hW1, show (1 : H.subgroup)⁻¹ ∈ W by simpa only [inv_one] using hW1⟩
    obtain ⟨A, hA, hAV⟩ := hTrace V hV
    let D : Set S.subgroup := S.subgroup.subtype ⁻¹' VaughtTransforms.delta V A
    have hD : IsOpen D := soleckiStage_vaughtOpen H a V A hV hA
    have hD1 : (1 : S.subgroup) ∈ D := by
      change ¬IsMeagre {g : H.subgroup | g ∈ V ∧ g • (1 : G) ∈ A}
      have hSection : {g : H.subgroup | g ∈ V ∧ g • (1 : G) ∈ A} = V := by
        ext g
        change (g ∈ V ∧ (g : G) * 1 ∈ A) ↔ g ∈ V
        rw [mul_one]
        change (g ∈ V ∧ g ∈ H.subgroup.subtype ⁻¹' A) ↔ g ∈ V
        rw [hAV, and_self]
      rw [hSection]
      exact not_isMeagre_of_isOpen hV ⟨1, hV1⟩
    refine Filter.mem_comap.mpr ⟨D, hD.mem_nhds hD1, ?_⟩
    intro x hx
    change ¬IsMeagre {g : H.subgroup | g ∈ V ∧ g • (x : G) ∈ A} at hx
    have hWitness : {g : H.subgroup | g ∈ V ∧ g • (x : G) ∈ A}.Nonempty := by
      by_contra hEmpty
      rw [not_nonempty_iff_eq_empty.mp hEmpty] at hx
      exact hx IsMeagre.empty
    obtain ⟨g, hgv, hga⟩ := hWitness
    have hProd : g * x ∈ V := by
      rw [← hAV]
      exact hga
    have hgInv : g⁻¹ ∈ W := hgv.2
    have hxProd : g⁻¹ * (g * x) ∈ W * W := Set.mul_mem_mul hgInv hProd.1
    simpa only [inv_mul_cancel_left] using hWW hxProd
  have hGδ : IsGδ (i.range : Set S.subgroup) :=
    isGδ_range_of_dense_isInducing hiInduces hiDense
  have hTop : i.range = ⊤ := subgroup_eq_top_of_dense_isGδ i.range hGδ hiDense
  apply PolishSubgroup.eq_of_subgroup_eq
  apply le_antisymm ?_ hInc
  intro x hx
  have hIn : (⟨x, hx⟩ : S.subgroup) ∈ i.range := by rw [hTop]; exact Subgroup.mem_top _
  obtain ⟨z, hz⟩ := hIn
  have he : (z : G) = x := congrArg Subtype.val hz
  exact he ▸ z.property

/-- Open trace degree at `a` holds precisely when the actual stage has stabilized. -/
theorem sourceHasOpenTrace_iff_stage_eq (H : PolishSubgroup G) (a : CountableOrdinal) :
    sourceHasOpenTrace H a ↔ soleckiStage H a = H := by
  refine ⟨soleckiStage_eq_of_sourceHasOpenTrace H a, ?_⟩
  intro hStage
  have h := (soleckiStage_openTrace_and_cumulative H a).1
  unfold SoleckiStageOpenTrace at h
  rwa [hStage] at h

/-- The least countable ordinal at which the actual Solecki tower reaches its source. -/
-- @node: def:solecki-rank
noncomputable def soleckiRank (H : PolishSubgroup G) : Ordinal.{0} :=
  sInf {ξ | ∃ a : CountableOrdinal, a.val = ξ ∧ soleckiStage H a = H}

/-- The least countable ordinal giving all source open sets as ambient additive traces. -/
-- @node: def:definition-degree
noncomputable def saintRaymondRank (H : PolishSubgroup G) : Ordinal.{0} :=
  sInf {ξ | ∃ a : CountableOrdinal, a.val = ξ ∧ sourceHasOpenTrace H a}

/-- The set defining the Solecki rank is nonempty and its ordinal infimum is attained. -/
theorem exists_soleckiRank_stage_eq (H : PolishSubgroup G) :
    ∃ a : CountableOrdinal, a.val = soleckiRank H ∧ soleckiStage H a = H := by
  obtain ⟨a, ha⟩ := exists_isLeast_soleckiStage_eq_source H
  exact csInf_mem (s := {ξ | ∃ b : CountableOrdinal, b.val = ξ ∧ soleckiStage H b = H})
    ⟨a.val, a, rfl, ha.1⟩

/-- Theorem 8.2. The two ordinal ranks agree for every Polish subgroup of a Polish group. -/
-- @node: thm:thm-saint-raymond-rank
theorem thm_saint_raymond_rank (H : PolishSubgroup G) : saintRaymondRank H = soleckiRank H := by
  unfold saintRaymondRank soleckiRank
  congr 1
  ext ξ
  simp only [mem_ofPred_eq, sourceHasOpenTrace_iff_stage_eq]

end Papers.ComplexityPolishSubgroups20261115
