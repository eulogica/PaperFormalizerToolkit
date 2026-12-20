module

public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
public import Mathlib.Topology.Algebra.Group.Basic

/-!
# Non-Archimedean products and induced subgroups

These use mathlib's actual open-subgroup-neighborhood definition. They supply the
non-Archimedean part of the diagonal construction, without replacing it by a weaker predicate.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Filter Topology

/-- Pulling a non-Archimedean topology back along an inducing homomorphism preserves the
open-subgroup neighborhood basis. Injectivity is not needed for this topological assertion. -/
theorem nonarchimedean_of_isInducing {G H : Type*} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [NonarchimedeanGroup H]
    (f : G →* H) (hf : IsInducing f) : NonarchimedeanGroup G := by
  refine { toIsTopologicalGroup := hf.topologicalGroup f, is_nonarchimedean := ?_ }
  intro U hU
  rw [hf.nhds_eq_comap 1] at hU
  obtain ⟨V, hV, hVU⟩ := Filter.mem_comap.1 hU
  have hV' : V ∈ 𝓝 (1 : H) := by simpa only [map_one] using hV
  obtain ⟨W, hWV⟩ := NonarchimedeanGroup.is_nonarchimedean V hV'
  exact ⟨W.comap f hf.continuous, fun x hx ↦ hVU (hWV hx)⟩

/-- Arbitrary products of non-Archimedean groups are non-Archimedean. -/
theorem nonarchimedean_pi {ι : Type*} {X : ι → Type*} [∀ i, Group (X i)]
    [∀ i, TopologicalSpace (X i)] [∀ i, NonarchimedeanGroup (X i)] :
    NonarchimedeanGroup (∀ i, X i) := by
  classical
  refine { toIsTopologicalGroup := inferInstance, is_nonarchimedean := ?_ }
  intro U hU
  rw [nhds_pi] at hU
  obtain ⟨I, hI, t, ht, hIU⟩ := Filter.mem_pi.1 hU
  choose V hV using fun i ↦ NonarchimedeanGroup.is_nonarchimedean (t i) (ht i)
  let W : Subgroup (∀ i, X i) :=
    { carrier := I.pi fun i ↦ (V i : Set (X i))
      one_mem' := by intro i hi; exact (V i).one_mem
      mul_mem' := by intro x y hx hy i hi; exact (V i).mul_mem (hx i hi) (hy i hi)
      inv_mem' := by intro x hx i hi; exact (V i).inv_mem (hx i hi) }
  refine ⟨{ W with isOpen' := isOpen_set_pi hI fun i _ ↦ (V i).isOpen }, ?_⟩
  intro x hx
  apply hIU
  intro i hi
  exact hV i (hx i hi)

/-- Every subgroup with its inherited topology is non-Archimedean if the ambient group is. -/
theorem nonarchimedean_subgroup {H : Type*} [Group H] [TopologicalSpace H]
    [NonarchimedeanGroup H] (S : Subgroup H) : NonarchimedeanGroup S :=
  nonarchimedean_of_isInducing S.subtype IsInducing.subtypeVal

#print axioms nonarchimedean_of_isInducing
#print axioms nonarchimedean_pi
#print axioms nonarchimedean_subgroup

end Papers.ComplexityPolishSubgroups20261115
