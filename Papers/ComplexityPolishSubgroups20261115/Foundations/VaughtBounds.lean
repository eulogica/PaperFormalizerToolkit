module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.VaughtBoundStatement

/-!
# Registered exact published Vaught-transform bound

The disclosed input is Gao, Invariant Descriptive Set Theory (Chapman & Hall/CRC, 2009),
Theorem 3.2.7, printed p. 78. The actual classes and transforms are implemented independently.
All source hypotheses are explicit; the two consumers are projections of the exact theorem.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

universe u v

namespace Literature

/-- Gao 2009, Theorem 3.2.7, p. 78. This exact published input is a disclosed literature axiom. -/
axiom gaoVaughtTransformBound :
  ∀ (G : Type u) (X : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [PolishSpace G] [TopologicalSpace X] [PolishSpace X] [MulAction G X]
    [ContinuousSMul G X] (α : CountableOrdinal),
    1 ≤ α.val → ∀ (V : Set G), IsOpen V → V.Nonempty → ∀ (A : Set X),
      (BorelHierarchy.IsSigma X α.val A →
        BorelHierarchy.IsSigma X α.val (VaughtTransforms.delta V A)) ∧
      (BorelHierarchy.IsPi X α.val A →
        BorelHierarchy.IsPi X α.val (VaughtTransforms.star V A))

/-- The registered literal statement supplies precisely the independently reviewed proposition. -/
theorem gao327 : Gao327Statement.{u, v} := gaoVaughtTransformBound

end Literature

namespace VaughtTransforms

variable {G : Type u} {X : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [PolishSpace G] [TopologicalSpace X] [PolishSpace X] [MulAction G X]
  [ContinuousSMul G X]

/-- The nonmeagre-section transform preserves the actual positive Sigma pointclass. -/
-- @node: helper:gao-vaught-sigma-bound
theorem isSigma_delta (α : CountableOrdinal) (hα : 1 ≤ α.val)
    (V : Set G) (hV : IsOpen V) (hne : V.Nonempty) (A : Set X)
    (hA : BorelHierarchy.IsSigma X α.val A) :
    BorelHierarchy.IsSigma X α.val (delta V A) :=
  (Literature.gaoVaughtTransformBound G X α hα V hV hne A).1 hA

/-- The comeagre-section transform preserves the actual positive Pi pointclass. -/
-- @node: helper:gao-vaught-pi-bound
theorem isPi_star (α : CountableOrdinal) (hα : 1 ≤ α.val)
    (V : Set G) (hV : IsOpen V) (hne : V.Nonempty) (A : Set X)
    (hA : BorelHierarchy.IsPi X α.val A) :
    BorelHierarchy.IsPi X α.val (star V A) :=
  (Literature.gaoVaughtTransformBound G X α hα V hV hne A).2 hA

end VaughtTransforms

set_option pp.explicit true in
#print Literature.gaoVaughtTransformBound
#check Literature.gao327
#check VaughtTransforms.isSigma_delta
#check VaughtTransforms.isPi_star
#print axioms Literature.gaoVaughtTransformBound
#print axioms Literature.gao327
#print axioms VaughtTransforms.isSigma_delta
#print axioms VaughtTransforms.isPi_star

end Papers.ComplexityPolishSubgroups20261115
