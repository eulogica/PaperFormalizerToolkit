module
public import Papers.PedersenFellMooreRanks.Helpers.GroupRanks

/-!
# Robertson structural gate
-/

@[expose] public section

universe u

namespace Papers.PedersenFellMooreRanks


/-- L. C. Robertson (1969), A note on the structure of Moore groups, Theorem 1,
DOI 10.1090/S0002-9904-1969-12252-4; handle cite:robertson-1969-theorem-1.
Theorem 1 is on p.594; its Section 4 proof on p.596 selects the subgroup of elements
with relatively compact conjugacy classes, invariant under homeomorphic automorphisms.
Section 5.3, p.597 defines Aut[G] with those automorphisms. The displayed type uses the
closure-friendly equivalent formulation without an explicit closedness premise on H; the
complete source-correspondence argument is preserved in the independent Robertson review. -/
-- @source-axiom: thm:robertson
axiom robertsonStatement :
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G],
  IsMooreGroup G ↔ ∃ H : Subgroup G, IsTopologicallyCharacteristic G H ∧ H.FiniteIndex ∧
    (∃ (K : Type u) (_ : Group K) (_ : TopologicalSpace K) (_ : IsTopologicalGroup K)
      (_ : CompactSpace K) (_ : T2Space K) (f : H →ₜ* K), Assumptions.pin_23 G H K f) ∧
    IsCompact (closure (commutator H : Set H))


end Papers.PedersenFellMooreRanks
