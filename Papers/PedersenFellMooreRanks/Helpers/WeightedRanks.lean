module
public import Papers.PedersenFellMooreRanks.Helpers.OpenRestriction

/-!
# Bounds and neighborhood realization of weighted ranks
-/

@[expose] public section

universe u

namespace Papers.PedersenFellMooreRanks


open Set Ordinal Order
-- @env: S1
variable {X : Type u} [TopologicalSpace X]
namespace Assumptions
-- @node: ass:neigh-realizes-point
/-- For [a point x](hyp:x), [the neighborhood-realization assumption](goal) says that x
belongs to the whole space. -/
def neigh_realizes_point (x : X) : Prop := x ∈ (univ : Set X) -- @realizes x(point of X)
end Assumptions

-- @node: lem:r-oo
/-- If [the natural-valued weight makes the space a preliminary weighted space](hyp:hX),
[its rank is at most omega times its order; moreover, if its order is a successor β + 1,
its rank lies between omega times β plus one and omega times (β + 1), inclusive](goal). -/
lemma spaceRank_le_omega_order (w : X → ℕ) (hX : PreliminarySpace X w)
    :
    spaceRank w ≤ omega0 * spaceOrder w ∧
    ∀ β : Ordinal.{u}, Assumptions.r_oo_successor_order w β →
      omega0 * β + 1 ≤ spaceRank w ∧ spaceRank w ≤ omega0 * (β + 1) := by
  have hupper : spaceRank w ≤ omega0 * spaceOrder w := by
    apply Ordinal.iSup_le
    intro x
    calc
      pointRank w x ≤ omega0 * (pointOrder w x + 1) := by
        rw [pointRank, mul_add_one]
        exact ((add_lt_add_iff_left _).2 (natCast_lt_omega0 (w x))).le
      _ ≤ omega0 * spaceOrder w := by
        apply mul_le_mul_right
        rw [preliminary_spaceOrder_eq_sup w hX]
        exact Ordinal.le_iSup _ x
  refine ⟨hupper, fun β hβ ↦ ⟨?_, ?_⟩⟩
  · have hsup : β < ⨆ x, pointOrder w x + 1 := by
      rw [← preliminary_spaceOrder_eq_sup w hX]
      exact (lt_add_one β).trans_eq hβ.symm
    obtain ⟨x, hx⟩ := Ordinal.lt_iSup_iff.mp hsup
    have ho : β ≤ pointOrder w x := lt_add_one_iff.mp hx
    obtain ⟨_, _, hpos⟩ := hX.qualification
    calc
      omega0 * β + 1 ≤ pointRank w x := by
        change omega0 * β + 1 ≤ omega0 * pointOrder w x + (w x : Ordinal.{u})
        apply add_le_add (mul_le_mul_right ho _)
        exact_mod_cast hpos x
      _ ≤ spaceRank w := Ordinal.le_iSup _ x
  · exact hupper.trans_eq (congrArg (omega0 * ·) hβ)

-- @node: lem:neigh-realizes
/-- If [the natural-valued weight makes the space a preliminary weighted space](hyp:hX)
and [x belongs to the whole space](hyp:hx), [there is an open neighborhood of x whose rank
for the restricted weight equals the point rank of x](goal). -/
lemma exists_open_rank_eq_pointRank (w : X → ℕ) (hX : PreliminarySpace X w)
    (x : X) (hx : Assumptions.neigh_realizes_point x) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      pointRank w x = spaceRank (fun y : U ↦ w y.1) := by
  have hxstr := mem_weightStratum_pointOrder w hX x
  rw [weightStratum_eq_localConstancyLocus] at hxstr
  obtain ⟨_, U, hU, hxU, hconst⟩ := hxstr
  have hr (y : U) : pointRank w y.1 = pointRank (fun z : U ↦ w z.1) y :=
    ((openRestriction w U hU).2 y).2
  refine ⟨U, hU, hxU, le_antisymm ?_ ?_⟩
  · rw [hr ⟨x, hxU⟩]
    exact Ordinal.le_iSup (pointRank (fun y : U ↦ w y.1)) ⟨x, hxU⟩
  · apply Ordinal.iSup_le
    intro y
    rw [← hr y]
    by_cases hlt : pointOrder w y.1 < pointOrder w x
    · calc
        pointRank w y.1 ≤ omega0 * (pointOrder w y.1 + 1) := by
          rw [pointRank, mul_add_one]
          exact ((add_lt_add_iff_left _).2 (natCast_lt_omega0 (w y.1))).le
        _ ≤ omega0 * pointOrder w x := mul_le_mul_right (add_one_le_of_lt hlt) _
        _ ≤ pointRank w x := le_self_add
    · have hyD : y.1 ∈ weightDerivative w (pointOrder w x) :=
        (mem_weightDerivative_iff_le_pointOrder w hX y.1 _).mpr (le_of_not_gt hlt)
      have hwy : w y.1 = w x := hconst y.1 ⟨y.2, hyD⟩
      have hystr : y.1 ∈ weightStratum w (pointOrder w x) := by
        rw [weightStratum_eq_localConstancyLocus]
        exact ⟨hyD, U, hU, y.2, fun z hz ↦ (hconst z hz).trans hwy.symm⟩
      obtain ⟨β, _, hu⟩ := preliminary_stratum_exists w hX y.1
      have ho : pointOrder w y.1 = pointOrder w x :=
        (hu _ (mem_weightStratum_pointOrder w hX y.1)).trans (hu _ hystr).symm
      exact le_of_eq (by simp only [pointRank, ho, hwy])


end Papers.PedersenFellMooreRanks
