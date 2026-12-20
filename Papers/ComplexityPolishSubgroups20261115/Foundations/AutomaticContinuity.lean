module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.IntrinsicContinuity

/-!
# Registered published automatic continuity and its actual subgroup consumers

The sole additional axiom is the full statement of Kechris, Classical Descriptive Set Theory
(Springer1995), Theorem9.10, printedp61. Its raw source/hash, exact type correspondence,
repository search and consumers are recorded in this run's source-axiom/authorization ledgers.
No result of an excluded corrected work is assumed.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open TopologicalSpace

universe u v

namespace Literature

/-- Kechris1995, Theorem9.10, p61: a Baire-measurable homomorphism from a Baire topological
group to a separable topological group is continuous. This is a disclosed literature axiom. -/
axiom kechrisAutomaticContinuity :
  ∀ (G : Type u) (H : Type v) [Group G] [Group H] [TopologicalSpace G]
    [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
    [BaireSpace G] [SeparableSpace H] (f : G →* H),
    BaireMeasurableMap f → Continuous f

end Literature

namespace PolishSubgroup

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]

/-- The actual intrinsic-to-ambient inclusion is continuous, using the registered exact
published automatic-continuity input. -/
-- @node: helper:intrinsic-inclusion-continuous
theorem continuous_inclusion (H : PolishSubgroup G) :
    @Continuous H.subgroup G H.topology inferInstance (fun x ↦ (x : G)) :=
  continuous_inclusion_of_automaticContinuity Literature.kechrisAutomaticContinuity H

/-- Every actual inclusion between intrinsic Polish subgroups is continuous. -/
-- @node: helper:intrinsic-subgroup-inclusion-continuous
theorem continuous_subgroup_inclusion {H K : PolishSubgroup G} (h : H.subgroup ≤ K.subgroup) :
    @Continuous H.subgroup K.subgroup H.topology K.topology (inclusion h) :=
  continuous_subgroup_inclusion_of_automaticContinuity Literature.kechrisAutomaticContinuity h

end PolishSubgroup

set_option pp.explicit true in
#print Literature.kechrisAutomaticContinuity

#check PolishSubgroup.continuous_inclusion
#check PolishSubgroup.continuous_subgroup_inclusion
#print axioms Literature.kechrisAutomaticContinuity
#print axioms PolishSubgroup.continuous_inclusion
#print axioms PolishSubgroup.continuous_subgroup_inclusion

end Papers.ComplexityPolishSubgroups20261115
