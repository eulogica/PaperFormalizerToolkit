module
public import Toolkit.Staging.PedersenFellMooreRanksAThmRobertson.RelativelyCompactConjugacy

/-!
# The subgroup of relatively compact conjugacy classes

The canonical paper name reuses the existing subgroup construction, retaining its import
provenance. Openness and finite index in the Moore setting remain the existing host theorem.
-/

@[expose] public section

universe u

namespace Papers.PedersenFellMooreRanks

-- @env: S3
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  -- @realizes G(Hausdorff topological group carrying the conjugacy-class subgroup)

-- @node: def:fell-constraint-fc-subgroup
/-- For [the Hausdorff topological group G](hyp:G), [the subgroup of elements whose
conjugacy classes have compact closure](goal) is the relatively compact conjugacy subgroup. -/
def fellConstraintFCSubgroup : Subgroup G :=
  Toolkit.Tricks.Topology.relativelyCompactConjugacySubgroup G
  -- @realizes G_\mathrm{FC}(subgroup with the actual relatively compact conjugacy carrier)

end Papers.PedersenFellMooreRanks
