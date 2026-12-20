module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.Algebra.Group.Defs

/-!
# Polish subgroups with their intrinsic topology

The data are the subgroup, its intrinsic Polish group topology, its ambient Borel carrier,
and equality of intrinsic and inherited Borel structures, as in manuscript lines 75–83,
499–538. The topology is not required to be the ambient subspace topology. In particular,
continuity of the inclusion is not inserted as an assumed field: it must be derived.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open MeasureTheory

/-- A Polish subgroup carries an intrinsic Polish group topology compatible with the ambient
Borel structure; its carrier is a Borel subset of the ambient group. -/
structure PolishSubgroup (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [PolishSpace G] where
  subgroup : Subgroup G
  topology : TopologicalSpace subgroup
  polish : @PolishSpace subgroup topology
  topologicalGroup : @IsTopologicalGroup subgroup topology subgroup.toGroup
  borel_carrier : @MeasurableSet G (borel G) (subgroup : Set G)
  borel_eq : @borel subgroup topology =
    MeasurableSpace.comap (fun x : subgroup ↦ (x : G)) (borel G)

namespace PolishSubgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]

/-- The intrinsic-to-ambient inclusion is Borel measurable, by compatibility. -/
theorem measurable_inclusion (H : PolishSubgroup G) :
    @Measurable H.subgroup G (@borel H.subgroup H.topology) (borel G)
      (fun x ↦ (x : G)) := by
  rw [H.borel_eq]
  exact measurable_iff_comap_le.2 le_rfl

/-- The underlying map between two included subgroups. This definition does not assume its
continuity or supply a new topology. -/
def inclusion {H K : PolishSubgroup G} (h : H.subgroup ≤ K.subgroup) : H.subgroup →* K.subgroup :=
  { toFun := fun x ↦ ⟨(x : G), h x.property⟩
    map_one' := rfl
    map_mul' := fun _ _ ↦ rfl }

/-- Every inclusion of Polish subgroups is Borel measurable for the two intrinsic Borel
structures. Continuity requires the separate automatic-continuity theorem. -/
theorem measurable_subgroup_inclusion {H K : PolishSubgroup G} (h : H.subgroup ≤ K.subgroup) :
    @Measurable H.subgroup K.subgroup (@borel H.subgroup H.topology)
      (@borel K.subgroup K.topology) (inclusion h) := by
  rw [H.borel_eq, K.borel_eq, measurable_iff_comap_le, MeasurableSpace.comap_comp]
  exact le_rfl

end PolishSubgroup

#check PolishSubgroup
#check PolishSubgroup.measurable_inclusion
#check PolishSubgroup.measurable_subgroup_inclusion
#print axioms PolishSubgroup.measurable_inclusion
#print axioms PolishSubgroup.measurable_subgroup_inclusion

end Papers.ComplexityPolishSubgroups20261115
