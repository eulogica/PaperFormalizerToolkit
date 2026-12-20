module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.VaughtTransforms
public import Papers.ComplexityPolishSubgroups20261115.Foundations.BorelHierarchy
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.MetricSpace.Polish

/-!
# A typed statement candidate for the exact published Vaught bound

Gao, Invariant Descriptive Set Theory (Chapman & Hall/CRC,2009), Theorem3.2.7,p78.
This module defines the precise proposition only. It does NOT assert or prove the proposition
and introduces no literature axiom. Both pointclasses and transforms are the actual implemented
definitions; continuity of the group action and all source hypotheses are explicit.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.Literature

universe u v

/-- Exact full source statement, at a positive countable ordinal and nonempty open parameter.
This is a proposition definition, not an assumed theorem. -/
def Gao327Statement : Prop :=
  ∀ (G : Type u) (X : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [PolishSpace G] [TopologicalSpace X] [PolishSpace X] [MulAction G X]
    [ContinuousSMul G X] (α : CountableOrdinal),
    1 ≤ α.val → ∀ (V : Set G), IsOpen V → V.Nonempty → ∀ (A : Set X),
      (BorelHierarchy.IsSigma X α.val A →
        BorelHierarchy.IsSigma X α.val (VaughtTransforms.delta V A)) ∧
      (BorelHierarchy.IsPi X α.val A →
        BorelHierarchy.IsPi X α.val (VaughtTransforms.star V A))

set_option pp.explicit true in
#print Gao327Statement
#print axioms Gao327Statement

end Papers.ComplexityPolishSubgroups20261115.Literature
