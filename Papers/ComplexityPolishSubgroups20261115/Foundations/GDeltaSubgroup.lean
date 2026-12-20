module

public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Baire.Lemmas

/-!
# Dense G-delta subgroups and closedness

A dense G-delta subgroup of a Baire topological group is the whole group: its intersection
with a translate is nonempty by the Baire theorem. Applying this in the actual closed subgroup
closure proves that every G-delta subgroup of a Polish group is closed. This supplies the
source's category/Pettis consequence by an explicit checked category argument.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Topology

section Baire

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [BaireSpace G]

/-- A dense G-delta subgroup of a Baire topological group is the whole group. -/
theorem subgroup_eq_top_of_dense_isGδ (S : Subgroup G) (hGδ : IsGδ (S : Set G))
    (hd : Dense (S : Set G)) : S = ⊤ := by
  apply top_unique
  intro g _
  have hT : IsGδ ((fun x : G ↦ g * x) ⁻¹' (S : Set G)) :=
    IsGδ.preimage (continuous_const.mul continuous_id) hGδ
  have hdT : Dense ((fun x : G ↦ g * x) ⁻¹' (S : Set G)) :=
    hd.preimage (isOpenMap_mul_left g)
  obtain ⟨x, hx, hgx⟩ := (Dense.inter_of_Gδ hGδ hT hd hdT).nonempty
  have h : (g * x) * x⁻¹ ∈ S := S.mul_mem hgx (S.inv_mem hx)
  simpa only [mul_inv_cancel_right] using h

end Baire

section Polish

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]

/-- Every G-delta subgroup of a Polish group is closed, with no Polish-subgroup assumption. -/
theorem isClosed_subgroup_of_isGδ (S : Subgroup G) (hGδ : IsGδ (S : Set G)) :
    IsClosed (S : Set G) := by
  let C : Subgroup G := S.topologicalClosure
  let T : Subgroup C := S.comap C.subtype
  let : PolishSpace C := S.isClosed_topologicalClosure.polishSpace
  have hT : IsGδ (T : Set C) := IsGδ.preimage (f := fun x : C ↦ (x : G)) continuous_subtype_val hGδ
  have hd : Dense (T : Set C) := by
    apply IsInducing.subtypeVal.dense_iff.2
    intro x
    have he : (fun y : C ↦ (y : G)) '' (T : Set C) = (S : Set G) := by
      ext g
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · intro hg
        exact ⟨⟨g, S.le_topologicalClosure hg⟩, hg, rfl⟩
    change (x : G) ∈ closure ((fun y : C ↦ (y : G)) '' (T : Set C))
    rw [he]
    exact x.property
  have ht : T = ⊤ := subgroup_eq_top_of_dense_isGδ T hT hd
  have hCS : S.topologicalClosure ≤ S := by
    intro g hg
    have hx : (⟨g, hg⟩ : C) ∈ T := by
      rw [ht]
      trivial
    exact hx
  have heq : S.topologicalClosure = S := le_antisymm hCS S.le_topologicalClosure
  simpa only [heq] using S.isClosed_topologicalClosure

end Polish

#print axioms subgroup_eq_top_of_dense_isGδ
#print axioms isClosed_subgroup_of_isGδ

end Papers.ComplexityPolishSubgroups20261115
