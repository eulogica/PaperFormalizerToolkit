module
public import Papers.PedersenFellMooreRanks.Helpers.AbelianMooreBackground
public import Papers.PedersenFellMooreRanks.Helpers.MooreFiniteIndexCharacterization
public import Papers.PedersenFellMooreRanks.Helpers.CitedCompactGroups
public import Mathlib.Topology.Algebra.Group.ClosedSubgroup

/-! # The compact and Abelian finite-extension examples in the introduction -/

@[expose] public section

universe u

namespace Papers.PedersenFellMooreRanks

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G]

-- @node: helper:finite-compact-extension-moore
/-- If a locally compact Hausdorff group has a compact subgroup [of finite index](hyp:hindex),
[the group is Moore: every irreducible unitary representation is finite-dimensional](goal). -/
theorem finiteExtension_of_compact_isMoore (H : Subgroup G) [CompactSpace H]
    (hindex : H.FiniteIndex) : IsMooreGroup G := by
  let : H.FiniteIndex := hindex
  have hclosed : IsClosed (H : Set G) :=
    (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace H)).isClosed
  have hopen : IsOpen (H : Set G) := H.isOpen_of_isClosed_of_finiteIndex hclosed
  let : LocallyCompactSpace H := hopen.locallyCompactSpace
  exact finiteExtension_isMoore G H hopen hindex (compactGroup_isMoore H)

-- @node: helper:finite-abelian-extension-moore
/-- If a subgroup of a locally compact Hausdorff group [is closed](hyp:hclosed),
[has finite index](hyp:hindex), and [has commuting elements](hyp:hcomm), [the ambient group
is Moore: every irreducible unitary representation is finite-dimensional](goal). -/
theorem finiteExtension_of_abelian_isMoore (H : Subgroup G)
    (hclosed : IsClosed (H : Set G)) (hindex : H.FiniteIndex)
    (hcomm : ∀ x y : H, x * y = y * x) : IsMooreGroup G := by
  let : H.FiniteIndex := hindex
  let hGroup : Group H := inferInstance
  let : CommGroup H := { hGroup with mul_comm := hcomm }
  let : LocallyCompactSpace H := hclosed.locallyCompactSpace
  have hopen : IsOpen (H : Set G) := H.isOpen_of_isClosed_of_finiteIndex hclosed
  exact finiteExtension_isMoore G H hopen hindex (locallyCompactAbelian_isMoore H)

end Papers.PedersenFellMooreRanks
