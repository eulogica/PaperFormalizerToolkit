module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.CanonicalIntersection
public import Papers.ComplexityPolishSubgroups20261115.Foundations.DenseInduced

/-!
# The initial topology and directed density of the actual intersection

The topology identity is proved by unfolding the diagonal/range construction. The directed
hypothesis supplies actual continuous subgroup inclusions, not an assumed density conclusion.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.PolishSubgroup

open TopologicalSpace Function Set

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]

/-- The actual inclusion of the intersection in its nth member. -/
noncomputable def intersectionProjection (H : ℕ → PolishSubgroup G) (n : ℕ) :
    (intersection H).subgroup →* (H n).subgroup :=
  inclusion (by rw [intersection_subgroup]; exact iInf_le _ n)

@[simp] theorem intersectionProjection_coe (H : ℕ → PolishSubgroup G) (n : ℕ)
    (x : (intersection H).subgroup) : (intersectionProjection H n x : G) = x := rfl

/-- The constructed intrinsic topology is precisely the initial topology of the inclusions. -/
theorem intersection_topology (H : ℕ → PolishSubgroup G) :
    (intersection H).topology =
      ⨅ n, induced (intersectionProjection H n) (H n).topology := by
  let (n : ℕ) : TopologicalSpace (H n).subgroup := (H n).topology
  let (n : ℕ) : IsTopologicalGroup (H n).subgroup := (H n).topologicalGroup
  let (n : ℕ) : PolishSpace (H n).subgroup := (H n).polish
  let f := fun n ↦ (H n).subgroup.subtype
  let hi := commonValueHom_injective f (fun _ ↦ Subtype.val_injective)
  let e := MonoidHom.ofInjective hi
  change induced e.symm (induced Subtype.val Pi.topologicalSpace) = _
  rw [induced_compose, induced_to_pi]
  apply iInf_congr
  intro n
  congr 1
  funext x
  apply Subtype.ext
  exact ((e.symm x).property n).trans (MonoidHom.apply_ofInjective_symm hi x)

/-- Downward-directed intrinsic subgroup inclusions preserve density in the intersection. -/
theorem dense_intersection_of_directed (H : ℕ → PolishSubgroup G)
    (hdir : ∀ i j, ∃ k, (H k).subgroup ≤ (H i).subgroup ∧
      (H k).subgroup ≤ (H j).subgroup)
    {A : Set (intersection H).subgroup}
    (hA : ∀ n, @Dense (H n).subgroup (H n).topology (intersectionProjection H n '' A)) :
    @Dense (intersection H).subgroup (intersection H).topology A := by
  rw [intersection_topology]
  apply dense_iInf_induced_of_factorizations (fun n ↦ (H n).topology)
    (fun n ↦ intersectionProjection H n) (fun k i ↦ (H k).subgroup ≤ (H i).subgroup)
    hdir (fun h ↦ inclusion h) (fun h ↦ continuous_subgroup_inclusion h) ?_ hA
  intro k i h
  funext x
  apply Subtype.ext
  rfl

/-- For an ambient subset already contained in the intersection, its image under each
projection is exactly the same ambient subset regarded as a subset of that member. -/
theorem intersectionProjection_image (H : ℕ → PolishSubgroup G) (n : ℕ) (A : Set G)
    (hA : A ⊆ ((intersection H).subgroup : Set G)) :
    intersectionProjection H n '' {x : (intersection H).subgroup | (x : G) ∈ A} =
      {x : (H n).subgroup | (x : G) ∈ A} := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    refine ⟨⟨x, hA hx⟩, hx, ?_⟩
    apply Subtype.ext
    rfl

/-- The literal ambient-set density assertion in manuscript Lemma2.1. -/
-- @node: helper:directed-intersection-density
theorem dense_ambient_intersection_of_directed (H : ℕ → PolishSubgroup G)
    (hdir : ∀ i j, ∃ k, (H k).subgroup ≤ (H i).subgroup ∧
      (H k).subgroup ≤ (H j).subgroup)
    (A : Set G) (hSub : A ⊆ ((intersection H).subgroup : Set G))
    (hA : ∀ n, @Dense (H n).subgroup (H n).topology {x | (x : G) ∈ A}) :
    @Dense (intersection H).subgroup (intersection H).topology {x | (x : G) ∈ A} := by
  apply dense_intersection_of_directed H hdir
  intro n
  rw [intersectionProjection_image H n A hSub]
  exact hA n

#check intersection_topology
#check dense_ambient_intersection_of_directed
#print axioms intersection_topology
#print axioms dense_intersection_of_directed
#print axioms dense_ambient_intersection_of_directed

end Papers.ComplexityPolishSubgroups20261115.PolishSubgroup
