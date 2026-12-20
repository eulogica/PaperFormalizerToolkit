module
public import Papers.PedersenFellMooreRanks.Helpers.GroupRanks
public import Papers.PedersenFellMooreRanks.Helpers.MooreFiniteIndexCharacterization

/-!
# Moore finite-index inheritance gate
-/

@[expose] public section

universe u

namespace Papers.PedersenFellMooreRanks


/-- [Every open subgroup of finite index in a locally compact Hausdorff Moore group is
itself a Moore group](goal).

C. C. Moore (1972), Groups with finite dimensional irreducible representations,
Proposition 2.1, printed pp. 403–404; handle cite:moore-1972-proposition-2-1, DOI
10.1090/S0002-9947-1972-0302817-8. Only inheritance for open finite-index subgroups is borrowed;
the Type I conclusion and the closed-to-open implication are separate host steps. -/
-- Historical one-direction source leaf, retained as an exact proved projection.
-- @node: helper:moore-finite-index-legacy-projection
theorem mooreFiniteIndexStatement :
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G],
    IsMooreGroup G →
    ∀ H : Subgroup G, IsOpen (H : Set G) → H.FiniteIndex → IsMooreGroup H := by
  intro G _ _ _ _ _ hG H hH hindex
  exact (moore_openFiniteIndex_iff_source G H hH hindex).1 hG


end Papers.PedersenFellMooreRanks
