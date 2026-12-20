module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.BoundedStructureInvariantAction
public import Papers.ComplexityPolishSubgroups20261115.Helpers.CosetOrbitAction
public import Papers.ComplexityPolishSubgroups20261115.Helpers.FriedmanBinaryRelationReduction

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115

open Set

namespace CountableStructures.MembershipCode

/-- The orbit relation of the restricted action agrees with the restriction
of the bounded-code orbit relation. -/
theorem boundedRestrictedAction_orbit_iff {α : CountableOrdinal}
    (C : Set (BoundedCode α)) (hInvariant : ∀ c ∈ C, ∀ σ : Equiv.Perm ℕ, σ • c ∈ C)
    (c d : C) :
    letI := boundedRestrictedAction C hInvariant
    (∃ σ : Equiv.Perm ℕ, σ • c = d) ↔ (boundedOrbitSetoid α).r c.val d.val := by
  let _ := boundedRestrictedAction C hInvariant
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨σ, congrArg Subtype.val hσ⟩
  · rintro ⟨σ, hσ⟩
    exact ⟨σ, Subtype.ext hσ⟩

end CountableStructures.MembershipCode

namespace CosetComplexity

open CountableStructures CountableStructures.MembershipCode

universe u

/-- For an intermediate intrinsic Polish subgroup, the coset relation is
Borel bireducible with one continuous permutation action on a Polish space.
The maps come from the classwise embedding into the saturation of the
bounded-membership reduction. -/
theorem exists_polishPermOrbit_bireduction_intrinsicCoset
    (friedman : FriedmanBoundednessStatement.{u}) (gao : Literature.Gao446Statement.{0, 0})
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    {N K : PolishSubgroup G} (hNK : N.subgroup ≤ K.subgroup)
    (hAmbient : @CountableStructuresClassifiability G (borel G)
      (fun x y ↦ (x, y) ∈ relation N.subgroup)) :
    let i := PolishSubgroup.inclusion hNK
    ∃ (Y : Type) (tY : TopologicalSpace Y) (action : MulAction (Equiv.Perm ℕ) Y),
      letI := tY
      letI := action
      PolishSpace Y ∧ ContinuousSMul (Equiv.Perm ℕ) Y ∧
        ∃ (f : K.subgroup → Y) (g : Y → K.subgroup),
          @Measurable K.subgroup Y (@borel K.subgroup K.topology) (@borel Y tY) f ∧
          @Measurable Y K.subgroup (@borel Y tY) (@borel K.subgroup K.topology) g ∧
          (∀ x y, (x, y) ∈ relation i.range ↔ ∃ σ : Equiv.Perm ℕ, σ • f x = f y) ∧
          (∀ c d, (∃ σ : Equiv.Perm ℕ, σ • c = d) ↔ (g c, g d) ∈ relation i.range) := by
  let _ : TopologicalSpace N.subgroup := N.topology
  let _ : TopologicalSpace K.subgroup := K.topology
  let _ : PolishSpace N.subgroup := N.polish
  let _ : PolishSpace K.subgroup := K.polish
  let _ : IsTopologicalGroup N.subgroup := N.topologicalGroup
  let _ : IsTopologicalGroup K.subgroup := K.topologicalGroup
  let _ : MeasurableSpace N.subgroup := borel _
  let _ : MeasurableSpace K.subgroup := borel _
  let _ : BorelSpace N.subgroup := ⟨rfl⟩
  let _ : BorelSpace K.subgroup := ⟨rfl⟩
  let i := PolishSubgroup.inclusion hNK
  let _ := rightCosetAction i
  let _ : ContinuousSMul N.subgroup K.subgroup := ⟨continuous_intrinsic_rightCosetAction hNK⟩
  let E := fun x y : K.subgroup ↦ (x, y) ∈ relation i.range
  have hBorel : MeasurableSet {p : K.subgroup × K.subgroup | E p.1 p.2} := by
    rw [BorelSpace.measurable_eq (α := K.subgroup × K.subgroup)]
    exact measurableSet_intrinsicCosetRelation hNK
  obtain ⟨a, reduce, hMeas, hReduce⟩ :=
    FriedmanBinaryRelation.borelReducible_boundedOrbit_of_classifiability friedman E
      (relation_equivalence i.range) hBorel (countableStructuresClassifiable_intrinsicCoset hNK hAmbient)
  let α := friedmanRank a
  let F := boundedOrbitSetoid α
  have hReduceOrbit (x y : K.subgroup) :
      (∃ n : N.subgroup, n • x = y) ↔ F.r (reduce x) (reduce y) :=
    (rightCosetAction_orbit_iff i x y).trans (hReduce x y)
  let C : Set (BoundedCode α) := {c | ∃ x, F.r (reduce x) c}
  let forward : K.subgroup → C := fun x ↦ ⟨reduce x, ⟨x, F.iseqv.refl _⟩⟩
  obtain ⟨hC, hInvariant, hForward, backward, hBackward, _, _, hReverse⟩ :=
    boundedOrbit_classwise_embedding α reduce hMeas hReduceOrbit
  obtain ⟨τ, hPolish, hSame, hContinuous⟩ :=
    exists_polish_topology_for_boundedRestrictedAction gao C hC hInvariant
  refine ⟨C, τ, boundedRestrictedAction C hInvariant, hPolish, hContinuous,
    forward, backward, ?_, ?_, ?_, ?_⟩
  · rw [hSame]
    exact hForward
  · rw [hSame]
    exact hBackward
  · intro x y
    exact (hReduce x y).trans (boundedRestrictedAction_orbit_iff C hInvariant (forward x) (forward y)).symm
  · intro c d
    exact (boundedRestrictedAction_orbit_iff C hInvariant c d).trans
      ((hReverse c d).symm.trans (rightCosetAction_orbit_iff i (backward c) (backward d)))

end CosetComplexity
end Papers.ComplexityPolishSubgroups20261115
