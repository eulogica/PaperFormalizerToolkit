module
public import Papers.PedersenFellMooreRanks.Helpers.GroupRanks
public import Toolkit.Staging.PedersenFellMooreRanksAThmRobertson.MooreGroups

/-!
# Robertson's structure theorem for Moore groups
-/

@[expose] public section

universe u

namespace Papers.PedersenFellMooreRanks


/-- L. C. Robertson (1969), A note on the structure of Moore groups, Theorem 1,
DOI 10.1090/S0002-9904-1969-12252-4; handle cite:robertson-1969-theorem-1.
Theorem 1 is on p.594; its Section 4 proof on p.596 selects the subgroup of elements
with relatively compact conjugacy classes, invariant under homeomorphic automorphisms.
Section 5.3, p.597 defines Aut[G] with those automorphisms. The displayed type uses the
closure-friendly equivalent formulation without an explicit closedness premise on H.

The proof, in `Toolkit.Staging.PedersenFellMooreRanksAThmRobertson.MooreGroups` and the modules it
imports, does not use the paper's structure theory of Lie groups and inverse limits. -/
-- @quoted-node: thm:robertson
theorem robertsonStatement :
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G],
  IsMooreGroup G ↔ ∃ H : Subgroup G, IsTopologicallyCharacteristic G H ∧ H.FiniteIndex ∧
    (∃ (K : Type u) (_ : Group K) (_ : TopologicalSpace K) (_ : IsTopologicalGroup K)
      (_ : CompactSpace K) (_ : T2Space K) (f : H →ₜ* K), Assumptions.pin_23 G H K f) ∧
    IsCompact (closure (commutator H : Set H)) := by
  intro G _ _ _ _ _
  refine Toolkit.Tricks.Topology.legacy_isMoore_iff_paper_isMoore.symm.trans
    ((Toolkit.Tricks.Topology.isMoore_iff_exists_characteristic_finiteIndex G).trans ?_)
  rfl


end Papers.PedersenFellMooreRanks
