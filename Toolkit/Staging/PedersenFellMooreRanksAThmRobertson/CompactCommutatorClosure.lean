module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Topology.Algebra.Group.Basic

/-!
# Compact commutators and subgroup closure

The compactness of a subgroup's derived closure, measured in its subspace topology,
persists on passing to the subgroup's topological closure. This is a topology and
commutator lemma, independent of maximal almost periodicity and representation theory.
-/

public section

universe u

namespace Toolkit.Tricks.Topology

open scoped commutatorElement

/-- For [a subgroup](hyp:H) of [a Hausdorff topological group](hyp:G,hGroup,hTop,hG,hHaus),
if [its commutator subgroup has compact closure in the subgroup's subspace topology](hyp:hComm),
then [the commutator subgroup of its topological closure also has compact closure in that
closure's subspace topology](goal).

Map the original compact derived closure into the ambient group, where it is closed.
Continuity of the commutator map and density put all commutators of the closure into
that compact subgroup. Use the subgroup inclusion to transport compactness back to
the appropriate subtype. No local compactness, finite index, or MAP assumption is used. -/
theorem isCompact_commutator_closure_topologicalClosure
    {G : Type u} [hGroup : Group G] [hTop : TopologicalSpace G]
    [hG : IsTopologicalGroup G] [hHaus : T2Space G] (H : Subgroup G)
    (hComm : IsCompact (closure (commutator H : Set H))) :
    IsCompact (closure (commutator H.topologicalClosure : Set H.topologicalClosure)) := by
  let K : Subgroup G := (commutator H).topologicalClosure.map H.subtype
  have hK : IsCompact (K : Set G) :=
    hComm.image continuous_subtype_val
  have hKclosed : IsClosed (K : Set G) := hK.isClosed
  have hbase (x : G) (hx : x ∈ H) (y : G) (hy : y ∈ H) :
      ⁅x, y⁆ ∈ K := by
    apply Subgroup.mem_map.mpr
    refine ⟨⁅(⟨x, hx⟩ : H), (⟨y, hy⟩ : H)⁆, ?_, rfl⟩
    apply (commutator H).le_topologicalClosure
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have hfirst (y : G) (hy : y ∈ H) :
      ∀ x ∈ closure (H : Set G), ⁅x, y⁆ ∈ K := by
    apply closure_minimal (fun x hx => hbase x hx y hy)
    exact hKclosed.preimage
      ((continuous_id.mul continuous_const).mul continuous_id.inv |>.mul continuous_const)
  have hboth (x : G) (hx : x ∈ H.topologicalClosure) :
      ∀ y ∈ closure (H : Set G), ⁅x, y⁆ ∈ K := by
    apply closure_minimal (fun y hy => hfirst y hy x hx)
    exact hKclosed.preimage
      ((continuous_const.mul continuous_id).mul continuous_const |>.mul continuous_id.inv)
  have hderived : commutator H.topologicalClosure ≤ K.comap H.topologicalClosure.subtype := by
    rw [commutator_def]
    apply Subgroup.commutator_le.mpr
    intro x _ y _
    exact hboth x x.property y y.property
  have hpre : IsCompact ((Subtype.val : H.topologicalClosure → G) ⁻¹' (K : Set G)) := by
    apply (Topology.IsEmbedding.subtypeVal
      (p := fun x => x ∈ H.topologicalClosure)).isInducing.isCompact_preimage _ hK
    rw [Subtype.range_val_subtype]
    exact H.isClosed_topologicalClosure
  apply hpre.of_isClosed_subset isClosed_closure
  exact closure_minimal hderived (hKclosed.preimage continuous_subtype_val)

end Toolkit.Tricks.Topology
