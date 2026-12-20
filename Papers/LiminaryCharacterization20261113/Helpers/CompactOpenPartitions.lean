module

public import Mathlib.Order.Disjointed
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Compactness.LocallyCompact
public import Mathlib.Topology.Separation.Profinite

/-!
# Compact-open neighborhoods and disjoint refinements

These elementary topological constructions support the zero-dimensional AF realization. They
use only the actual topology of the base space.
-/

@[expose] public section

open Set Topology TopologicalSpace
open scoped Function Finset Topology

universe u

namespace Papers.LiminaryCharacterization20261113.Helpers

variable {X : Type u} [TopologicalSpace X] [T2Space X]

/-- If a set is [open](hyp:hU) and [contains the given point](hyp:hx), then
[there is a compact open set containing that point and contained in the original set](goal). -/
theorem exists_compact_open_nhds [LocallyCompactSpace X] [TotallyDisconnectedSpace X]
    {x : X} {U : Set X} (hU : IsOpen U) (hx : x ∈ U) :
    ∃ V : Set X, IsCompact V ∧ IsOpen V ∧ x ∈ V ∧ V ⊆ U := by
  obtain ⟨K, hK, hxK, hKU⟩ := exists_compact_subset hU hx
  have hBasis : TopologicalSpace.IsTopologicalBasis {s : Set X | IsClopen s} :=
    loc_compact_Haus_tot_disc_of_zero_dim
  obtain ⟨V, hV, hxV, hVK⟩ := hBasis.exists_subset_of_mem_open hxK isOpen_interior
  have hVcl : IsClopen V := hV
  have hVK' : V ⊆ K := hVK.trans interior_subset
  exact ⟨V, hK.of_isClosed_subset hVcl.1 hVK', hVcl.2, hxV, hVK'.trans hKU⟩

/-- If [every member of a finite family is compact and open](hyp:hV), then
[there is a family of the same size consisting of pairwise disjoint compact open sets,
each contained in an original member, with the same union as the original family](goal). -/
theorem compactOpen_disjointRefinement {n : ℕ} (V : Fin n → Set X)
    (hV : ∀ i, IsCompact (V i) ∧ IsOpen (V i)) :
    ∃ W : Fin n → Set X,
      (∀ i, IsCompact (W i) ∧ IsOpen (W i)) ∧
      (∀ i, ∃ j, W i ⊆ V j) ∧
      (⋃ i, W i) = ⋃ i, V i ∧
      Pairwise (Disjoint on W) := by
  classical
  let W : Fin n → Set X := disjointed V
  have hVcl (i : Fin n) : IsClopen (V i) := ⟨(hV i).1.isClosed, (hV i).2⟩
  have hWsubset (i : Fin n) : W i ⊆ V i := disjointed_le V i
  have hWcl (i : Fin n) : IsClopen (W i) := by
    change IsClopen (disjointed V i)
    rw [disjointed_eq_inter_compl]
    have hPrev : IsClopen (⋂ j ∈ Finset.Iio i, (V j)ᶜ) := by
      apply (Finset.Iio i).finite_toSet.isClopen_biInter
      intro j hj
      exact (hVcl j).compl
    have hPrevEq : (⋂ j < i, (V j)ᶜ) = ⋂ j ∈ Finset.Iio i, (V j)ᶜ := by
      ext x
      simp [Finset.mem_Iio]
    exact (hVcl i).inter (hPrevEq ▸ hPrev)
  have hWcompact (i : Fin n) : IsCompact (W i) :=
    (hV i).1.of_isClosed_subset (hWcl i).1 (hWsubset i)
  refine ⟨W, fun i ↦ ⟨hWcompact i, (hWcl i).2⟩, ?_, ?_, ?_⟩
  · intro i
    exact ⟨i, hWsubset i⟩
  · simpa [W] using (iUnion_disjointed (f := V))
  · simpa [W] using (disjoint_disjointed V)

end Papers.LiminaryCharacterization20261113.Helpers
