module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.DirectedDensity
public import Mathlib.Topology.Maps.Basic

/-!
# The induced-topology bridge for directed intersections

This implements the remaining pure-topological step of manuscript Lemma 2.1.
The separate existence of the canonical Polish topology on the intersection and the automatic
continuity of Polish-subgroup inclusions are not asserted in this module.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set TopologicalSpace Function Topology

/-- A set whose image is dense is dense for the topology induced by that map. -/
theorem dense_induced_of_dense_image {X Y : Type*} (t : TopologicalSpace Y) (f : X → Y)
    {A : Set X} (hA : @Dense Y t (f '' A)) : @Dense X (induced f t) A := by
  let : TopologicalSpace Y := t
  let : TopologicalSpace X := induced f t
  exact (IsInducing.induced f).dense_iff.2 fun x ↦ hA (f x)

/-- Continuous factorizations through a common directed refinement make the initial topology
preserve density. For subgroup intersections, `r k i` means that the kth subgroup is contained
in the ith, and the factorization maps are the inclusion maps. -/
theorem dense_iInf_induced_of_factorizations {X ι : Type*} [Nonempty ι]
    {Y : ι → Type*} (t : ∀ i, TopologicalSpace (Y i)) (f : ∀ i, X → Y i)
    (r : ι → ι → Prop) (hr : ∀ i j, ∃ k, r k i ∧ r k j)
    (g : ∀ {k i}, r k i → Y k → Y i)
    (hg : ∀ {k i} (h : r k i), Continuous[t k, t i] (g h))
    (hf : ∀ {k i} (h : r k i), f i = g h ∘ f k)
    {A : Set X} (hA : ∀ i, @Dense (Y i) (t i) (f i '' A)) :
    @Dense X (⨅ i, induced (f i) (t i)) A := by
  apply dense_iInf_of_directed
  · intro i j
    obtain ⟨k, hki, hkj⟩ := hr i j
    refine ⟨k, ?_, ?_⟩
    · have h := induced_mono (g := f k) (continuous_iff_le_induced.1 (hg hki))
      simpa only [induced_compose, ← hf hki] using h
    · have h := induced_mono (g := f k) (continuous_iff_le_induced.1 (hg hkj))
      simpa only [induced_compose, ← hf hkj] using h
  · intro i
    exact dense_induced_of_dense_image (t i) (f i) (hA i)

#check dense_induced_of_dense_image
#check dense_iInf_induced_of_factorizations
#print axioms dense_induced_of_dense_image
#print axioms dense_iInf_induced_of_factorizations

end Papers.ComplexityPolishSubgroups20261115
