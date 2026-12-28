module
public import Papers.PedersenFellMooreRanks.Helpers.GroupRanks
public import Papers.PedersenFellMooreRanks.Helpers.FiniteIndexMoore
public import Papers.PedersenFellMooreRanks.Helpers.OpenSubgroupCStarEmbedding

/-!
# Moore groups and open subgroups of finite index

A locally compact Hausdorff group is a Moore group if and only if a given open subgroup of finite
index is one (C. C. Moore, 1972, Proposition 2.1). For the passage from the group to the subgroup,
every irreducible representation of an open subgroup occurs in the restriction of an irreducible
representation of the group. This half does not use the index. For the converse, an irreducible
representation of the group is a finite sum of translates of an irreducible representation of the
subgroup.
-/

@[expose] public section

universe u

namespace Papers.PedersenFellMooreRanks

/-- [Every open subgroup](hyp:hH) [of a Moore group](hyp:hG) [is a Moore group](goal). The index is
not assumed to be finite. -/
-- @node: helper:open-subgroup-moore
theorem isMooreGroup_of_isOpen
    (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] (H : Subgroup G)
    (hH : IsOpen (H : Set G)) (hG : IsMooreGroup G) : IsMooreGroup H := fun σ ↦ by
  have : LocallyCompactSpace H := hH.isOpenEmbedding_subtypeVal.locallyCompactSpace
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  obtain ⟨π, V, -⟩ := OpenSubgroupEmbedding.exists_irreducible_isometry (ι := H.subtype)
    hH.isOpenEmbedding_subtypeVal σ
  have : FiniteDimensional ℂ π.1.H := hG π
  exact Module.Finite.of_injective V.toLinearMap V.injective

/-- [For an open subgroup H of G](hyp:hH) [of finite index](hyp:hindex), [G is a Moore group if and
only if H is a Moore group](goal). This is Proposition 2.1 of C. C. Moore (1972), printed p. 403. -/
-- @node: lem:moore-type-i
theorem moore_openFiniteIndex_iff_source
    (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] (H : Subgroup G)
    (hH : IsOpen (H : Set G)) (hindex : H.FiniteIndex) :
    IsMooreGroup G ↔ IsMooreGroup H :=
  ⟨isMooreGroup_of_isOpen G H hH, isMooreGroup_of_finiteIndex G H hindex⟩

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
