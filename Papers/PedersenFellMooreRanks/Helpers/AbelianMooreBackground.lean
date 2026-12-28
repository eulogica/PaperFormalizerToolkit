module
public import Papers.PedersenFellMooreRanks.Helpers.Semidirect
public import Papers.PedersenFellMooreRanks.Helpers.ElementaryDihedralMoore

/-!
# Every locally compact Abelian group is Moore

By Schur's lemma the operators of an irreducible unitary representation of an Abelian group are
scalars, so the representation is one-dimensional. No countability is assumed.
-/

@[expose] public section

universe u

namespace Papers.PedersenFellMooreRanks

-- @node: helper:locally-compact-abelian-moore
/-- Every [locally compact Hausdorff abelian topological group B](hyp:B)
[is a Moore group: all its irreducible strongly continuous unitary representations are
finite-dimensional](goal). -/
theorem locallyCompactAbelian_isMoore (B : Type u) [CommGroup B] [TopologicalSpace B]
    [IsTopologicalGroup B] [LocallyCompactSpace B] [T2Space B] : IsMooreGroup B :=
  isMooreGroup_of_commute B mul_comm

end Papers.PedersenFellMooreRanks
