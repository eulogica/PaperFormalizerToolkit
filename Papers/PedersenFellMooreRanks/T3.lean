module
public import Papers.PedersenFellMooreRanks.T4
public import Papers.PedersenFellMooreRanks.T5
public import Papers.PedersenFellMooreRanks.T6
public import Papers.PedersenFellMooreRanks.Helpers.CitedMoore

/-!
# pedersenRank_lt_omega_sq
-/

public section

universe u

namespace Papers.PedersenFellMooreRanks


open Ordinal
-- @env: S3
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G]
-- @node: thm:pedersen-rank-bound
/-- If [G is second countable and every irreducible unitary representation of G is
finite dimensional](hyp:hG), then [its Pedersen rank is strictly less than ω²](goal). -/
theorem pedersenRank_lt_omega_sq (hG : Assumptions.pedersen_rank_bound_group G) :
    groupPedersenRank G < omega0 ^ 2 := by
  have hpre : PreliminarySpace (UnitaryDual G) (groupNaturalWeight G) :=
    groupDual_preliminary G (show Assumptions.pedersen_length_bound_group G from hG)
  have hbound : groupPedersenRank G ≤ omega0 * groupPedersenLength G := by
    simpa [groupPedersenRank, groupPedersenLength] using
      (spaceRank_le_omega_order (groupNaturalWeight G) hpre).1
  have hlength : groupPedersenLength G < omega0 :=
    pedersenLength_lt_omega G hG
  calc
    groupPedersenRank G ≤ omega0 * groupPedersenLength G := hbound
    _ < omega0 ^ 2 := by
      rw [pow_two]
      exact mul_lt_mul_of_pos_left hlength omega0_pos


end Papers.PedersenFellMooreRanks
