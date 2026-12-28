module

public import Papers.LiminaryCharacterization20261113.T8
public import Papers.LiminaryCharacterization20261113.Helpers.FellOneRealization
public import Mathlib.Topology.Separation.Lemmas

/-! # Topological and separability tools for independent Pedersen ranks -/

public section

namespace Papers.LiminaryCharacterization20261113

open Set Filter Topology TopologicalSpace
open scoped ZeroAtInfty

variable {X : Type} [TopologicalSpace X]

/-- [Every countable locally compact Hausdorff space has a basis of sets that are
both open and closed](goal). -/
-- @node: countable_fellOneZeroDimensional
lemma countable_fellOneZeroDimensional [Countable X] [LocallyCompactSpace X]
    [T2Space X] : FellOneZeroDimensional X := by
  exact loc_compact_Haus_tot_disc_of_zero_dim

end Papers.LiminaryCharacterization20261113
