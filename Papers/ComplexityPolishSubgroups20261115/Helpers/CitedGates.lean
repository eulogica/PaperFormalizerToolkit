module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiLimitReduction

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Order

universe u

/-- The source statement of Proposition 3.7, with the same countable ordinal used on
both sides of the reduction. -/
def FarahSoleckiLimitReduction : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    (H : PolishSubgroup G) (a : CountableOrdinal), (a.val = 0 ∨ IsSuccLimit a.val) →
    BorelHierarchy.IsPi G (1 + a.val + 1) (H.subgroup : Set G) →
    BorelHierarchy.IsPi G (1 + a.val) (H.subgroup : Set G)

/-- The cited reduction follows from the checked sharp bounds on the implemented stages. -/
-- @node: prop:proposition-fs-reduce
theorem farahSoleckiLimitReduction : FarahSoleckiLimitReduction.{u} := by
  intro G _ _ _ _ H a ha hH
  exact farahSoleckiLimitReduction_checked H a ha hH

end Papers.ComplexityPolishSubgroups20261115
