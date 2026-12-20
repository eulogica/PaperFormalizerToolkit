module

public import Papers.ComplexityPolishSubgroups20261115.Foundations.DualDifferenceCollapse
public import Papers.ComplexityPolishSubgroups20261115.Foundations.VaughtBounds

/-!
# Full source Lemma 3.2

The actual subgroup, dual-difference premise, and same-level Pi-or-Sigma conclusion are retained.
The proved conditional source argument is instantiated with the exact registered Gao theorem.
The literature dependencies are Gao 3.2.7 and Kechris 9.10; no corrected-work result is assumed.
-/

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.PolishSubgroup

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]

/-- A Polish subgroup in the dual difference class at a positive countable level belongs
to Pi or Sigma at that same level. This is the unconditional source Lemma 3.2. -/
-- @node: lem:lemma-difference
theorem dualDifference_collapse (H : PolishSubgroup G) (α : CountableOrdinal)
    (hα : 1 ≤ α.val)
    (hDual : BorelHierarchy.IsDifferencePi G α.val (H.subgroup : Set G)ᶜ) :
    BorelHierarchy.IsPi G α.val (H.subgroup : Set G) ∨
      BorelHierarchy.IsSigma G α.val (H.subgroup : Set G) :=
  dualDifference_collapse_of_gao Literature.gao327 H α hα hDual

set_option pp.explicit true in
#print dualDifference_collapse
#print axioms dualDifference_collapse

end Papers.ComplexityPolishSubgroups20261115.PolishSubgroup
