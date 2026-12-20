module

public import Mathlib.Topology.ClusterPt
public import Mathlib.Topology.Order

/-!
# Density in a directed common refinement of topologies

This is the finite-neighborhood mechanism in manuscript Lemma 2.1, source
lines 566–580. It is a helper, not yet the whole Polish-subgroup intersection lemma.
Mathlib orders topologies by reverse inclusion, so the common refinement is an `iInf`.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Filter Topology TopologicalSpace

/-- If a family of topologies is directed toward finer topologies, density in each topology
implies density in their common refinement. The nonempty index type is necessary. -/
theorem dense_iInf_of_directed {X ι : Type*} [Nonempty ι]
    (t : ι → TopologicalSpace X) (ht : Directed (· ≥ ·) t) {A : Set X}
    (hA : ∀ i, @Dense X (t i) A) : @Dense X (⨅ i, t i) A := by
  intro x
  apply (@mem_closure_iff_nhds X (⨅ i, t i) x A).2
  intro U hU
  rw [nhds_iInf] at hU
  have hn : Directed (· ≥ ·) (fun i ↦ @nhds X (t i) x) := by
    intro i j
    obtain ⟨k, hik, hjk⟩ := ht i j
    exact ⟨k, nhds_mono hik, nhds_mono hjk⟩
  obtain ⟨i, hi⟩ := (Filter.mem_iInf_of_directed hn U).1 hU
  exact (@mem_closure_iff_nhds X (t i) x A).1 (hA i x) U hi

#check dense_iInf_of_directed
#print axioms dense_iInf_of_directed

end Papers.ComplexityPolishSubgroups20261115
