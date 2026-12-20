module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.PolishIntersection
public import Papers.ComplexityPolishSubgroups20261115.Foundations.AutomaticContinuity

/-!
# The actual canonical intersection of compatible Polish subgroups

The intrinsic-to-ambient inclusions are proved continuous using the registered published9.10
input. The diagonal/range construction therefore applies to the manuscript's actual subgroup
data, with no extra continuity hypothesis. Density and topology-uniqueness bridges are separate.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.PolishSubgroup

open Function

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]

/-- The countable intersection, with its constructed compatible intrinsic Polish topology. -/
noncomputable def intersection (H : ℕ → PolishSubgroup G) : PolishSubgroup G := by
  letI (n : ℕ) : TopologicalSpace (H n).subgroup := (H n).topology
  letI (n : ℕ) : IsTopologicalGroup (H n).subgroup := (H n).topologicalGroup
  letI (n : ℕ) : PolishSpace (H n).subgroup := (H n).polish
  exact intersectionOfInjectiveHoms (fun n ↦ (H n).subgroup.subtype)
    (fun n ↦ continuous_inclusion (H n)) (fun _ ↦ Subtype.val_injective)

/-- The constructed object's carrier is exactly the original subgroup intersection. -/
theorem intersection_subgroup (H : ℕ → PolishSubgroup G) :
    (intersection H).subgroup = ⨅ n, (H n).subgroup := by
  change (commonValueHom (fun n ↦ (H n).subgroup.subtype)).range = ⨅ n, (H n).subgroup
  rw [commonValueHom_range]
  simp only [Subgroup.range_subtype]

/-- Non-Archimedean intrinsic subgroups have a non-Archimedean intrinsic intersection. -/
theorem intersection_nonarchimedean (H : ℕ → PolishSubgroup G)
    (hH : ∀ n, @NonarchimedeanGroup (H n).subgroup (H n).subgroup.toGroup (H n).topology) :
    @NonarchimedeanGroup (intersection H).subgroup (intersection H).subgroup.toGroup
      (intersection H).topology := by
  let (n : ℕ) : TopologicalSpace (H n).subgroup := (H n).topology
  let (n : ℕ) : NonarchimedeanGroup (H n).subgroup := hH n
  let (n : ℕ) : PolishSpace (H n).subgroup := (H n).polish
  exact intersectionOfInjectiveHoms_nonarchimedean (fun n ↦ (H n).subgroup.subtype)
    (fun n ↦ continuous_inclusion (H n)) (fun _ ↦ Subtype.val_injective)

#check intersection
#check intersection_subgroup
#check intersection_nonarchimedean
#print axioms intersection
#print axioms intersection_subgroup
#print axioms intersection_nonarchimedean

end Papers.ComplexityPolishSubgroups20261115.PolishSubgroup
