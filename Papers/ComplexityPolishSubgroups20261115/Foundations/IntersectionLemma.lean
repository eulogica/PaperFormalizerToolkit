module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.IntersectionTopology
public import Papers.ComplexityPolishSubgroups20261115.Foundations.TopologyUniqueness

/-!
# Manuscript Lemma2.1: countable intersections of Polish subgroups

All three conclusions are retained. Downward directedness is used only for the density clause;
the existence and non-Archimedean conclusions have no such restriction. The ambient subset A
is explicitly contained in the intersection and is dense for each actual intrinsic topology.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.PolishSubgroup

open Set

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]

omit [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G] in
/-- The all-coordinates-equal diagonal used here is exactly the adjacent-equality diagonal
in the source proof. Equality is always in the common ambient group. -/
theorem compatibleFamilies_iff_adjacent {X : ℕ → Type*} [∀ n, Group (X n)]
    (f : ∀ n, X n →* G) (x : ∀ n, X n) :
    x ∈ compatibleFamilies f ↔ ∀ n, f n (x n) = f (n + 1) (x (n + 1)) := by
  constructor
  · intro h n
    exact (h n).trans (h (n + 1)).symm
  · intro h n
    induction n with
    | zero => rfl
    | succ n ih => exact (h n).symm.trans ih

/-- The full three-part countable-intersection assertion, with the repaired directedness
hypothesis only in the density clause. Frozen manuscript541–552, proof554–581. -/
-- @node: lem:lemma-intersection-polishable
theorem countable_intersection_polish (H : ℕ → PolishSubgroup G) :
    ∃ K : PolishSubgroup G,
      K.subgroup = ⨅ n, (H n).subgroup ∧
      ((∀ n, @NonarchimedeanGroup (H n).subgroup (H n).subgroup.toGroup (H n).topology) →
        @NonarchimedeanGroup K.subgroup K.subgroup.toGroup K.topology) ∧
      ((∀ i j, ∃ k, (H k).subgroup ≤ (H i).subgroup ∧
          (H k).subgroup ≤ (H j).subgroup) →
        ∀ A : Set G, A ⊆ (K.subgroup : Set G) →
          (∀ n, @Dense (H n).subgroup (H n).topology {x | (x : G) ∈ A}) →
          @Dense K.subgroup K.topology {x | (x : G) ∈ A}) := by
  refine ⟨intersection H, intersection_subgroup H, intersection_nonarchimedean H, ?_⟩
  intro hdir A hSub hA
  exact dense_ambient_intersection_of_directed H hdir A hSub hA

/-- The constructed topology is canonical: every compatible Polish-subgroup datum with the
same intersection carrier is this datum. The topology is not selected to force density. -/
theorem intersection_unique (H : ℕ → PolishSubgroup G) (K : PolishSubgroup G)
    (hK : K.subgroup = ⨅ n, (H n).subgroup) : K = intersection H :=
  eq_of_subgroup_eq K (intersection H) (hK.trans (intersection_subgroup H).symm)

set_option pp.explicit true in
#print countable_intersection_polish
#print axioms countable_intersection_polish
#print axioms intersection_unique

end Papers.ComplexityPolishSubgroups20261115.PolishSubgroup
