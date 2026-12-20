module
public import Papers.PedersenFellMooreRanks.Helpers.GroupRanks

/-!
# The full published finite-index Moore characterization

This is a proposed source refinement of the existing one-direction Moore source. The old
public FQN can be retained as a proved projection. No live source or registry is modified.
-/

@[expose] public section

universe u

namespace Papers.PedersenFellMooreRanks

/-- Moore (1972), Proposition 2.1, printed p.403 / PDF p.3, asserts both directions of
finite-dimensional irreducibility inheritance across an open finite-index subgroup. -/
-- @source-axiom: lem:moore-type-i
axiom moore_openFiniteIndex_iff_source
    (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] (H : Subgroup G)
    (hH : IsOpen (H : Set G)) (hindex : H.FiniteIndex) :
    IsMooreGroup G ↔ IsMooreGroup H

/-- If [H is open in G](hyp:hH), [H has finite index in G](hyp:hindex), and
[every irreducible unitary representation of H is finite-dimensional](hyp:hMoore), then
[every irreducible unitary representation of G is finite-dimensional](goal). -/
theorem finiteExtension_isMoore
    (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] (H : Subgroup G)
    (hH : IsOpen (H : Set G)) (hindex : H.FiniteIndex) (hMoore : IsMooreGroup H) :
    IsMooreGroup G :=
  (moore_openFiniteIndex_iff_source G H hH hindex).2 hMoore

-- keep: Preserve moore_openFiniteIndex_iff as a public construction or compatibility law of the actual MooreFiniteIndexCharacterization background counterpart; these independently checked source-facing interfaces remain part of the full draft certificate.
/-- If [H is open in G](hyp:hH) and [has finite index in G](hyp:hindex), then
[every irreducible unitary representation of G is finite-dimensional if and only if
every irreducible unitary representation of H is finite-dimensional](goal). -/
theorem moore_openFiniteIndex_iff
    (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] (H : Subgroup G)
    (hH : IsOpen (H : Set G)) (hindex : H.FiniteIndex) :
    IsMooreGroup G ↔ IsMooreGroup H :=
  moore_openFiniteIndex_iff_source G H hH hindex

end Papers.PedersenFellMooreRanks
