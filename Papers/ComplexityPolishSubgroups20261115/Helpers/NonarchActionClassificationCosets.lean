module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.NonarchActionClassification
public import Papers.ComplexityPolishSubgroups20261115.Helpers.CosetOrbitAction

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115.CosetComplexity

open Set CountableStructures

/-- The left-coset relation of a non-Archimedean Polish subgroup is classifiable
by countable structures via the right-translation action on the ambient group. -/
theorem countableStructuresClassifiability_of_nonarchimedean_subgroup
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    (N : PolishSubgroup G) (hN : @NonarchimedeanGroup N.subgroup _ N.topology) :
    @CountableStructuresClassifiability G (borel G) (fun x y ↦ (x, y) ∈ relation N.subgroup) := by
  let _ : TopologicalSpace N.subgroup := N.topology
  let _ : PolishSpace N.subgroup := N.polish
  let _ : NonarchimedeanGroup N.subgroup := hN
  let _ : MeasurableSpace G := borel _
  let _ : BorelSpace G := ⟨rfl⟩
  let _ := rightCosetAction N.subgroup.subtype
  let _ : ContinuousSMul N.subgroup G :=
    ⟨continuous_rightCosetAction_smul N.subgroup.subtype N.continuous_inclusion⟩
  have hEq : (fun x y : G ↦ ∃ n : N.subgroup, n • x = y) =
      (fun x y ↦ (x, y) ∈ relation N.subgroup) := by
    funext x y
    apply propext
    simpa only [N.subgroup.range_subtype] using rightCosetAction_orbit_iff N.subgroup.subtype x y
  rw [← hEq]
  exact NonarchAction.countableStructuresClassifiability_of_nonarchimedean_action

end Papers.ComplexityPolishSubgroups20261115.CosetComplexity
