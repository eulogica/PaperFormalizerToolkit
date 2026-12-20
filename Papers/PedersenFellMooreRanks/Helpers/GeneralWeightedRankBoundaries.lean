module
public import Papers.PedersenFellMooreRanks.Helpers.WeightedRanks

/-! # Countability and empty-space boundaries for weighted ranks -/
@[expose] public section

namespace Papers.PedersenFellMooreRanks
open Set Ordinal Order
universe u
variable {X : Type u} [TopologicalSpace X]
-- @node: helper:preliminary-spaceOrder-countable
/-- If [the weighted space satisfies the preliminary-space assumptions](hyp:hX), then
[its space order is a countable ordinal](goal). -/
lemma preliminary_spaceOrder_countable (w : X → ℕ) (hX : PreliminarySpace X w) :
    (spaceOrder w).card ≤ Cardinal.aleph0 := by
  obtain ⟨α, hα, hempty⟩ := preliminary_derivative_exhausts w hX
  have hbound : spaceOrder w ≤ α := by
    rw [preliminary_spaceOrder_eq_sup w hX]
    apply Ordinal.iSup_le
    intro x
    apply add_one_le_of_lt
    apply lt_of_not_ge
    intro h
    have hx := (mem_weightDerivative_iff_le_pointOrder w hX x α).mpr h
    simp only [hempty, mem_empty_iff_false] at hx
  exact (Ordinal.card_le_card hbound).trans hα

-- @node: helper:preliminary-pointRank-countable
/-- If [the weighted space satisfies the preliminary-space assumptions](hyp:hX), then
[the rank of every point is a countable ordinal](goal). -/
lemma preliminary_pointRank_countable (w : X → ℕ) (hX : PreliminarySpace X w) (x : X) :
    (pointRank w x).card ≤ Cardinal.aleph0 :=
  (Ordinal.card_le_card (Ordinal.le_iSup (pointRank w) x)).trans
    (preliminary_spaceRank_countable w hX)

-- @node: helper:preliminary-spaceOrder-pos
/-- For a nonempty space, if [the weights satisfy the preliminary-space
assumptions](hyp:hX), then [the space order is strictly positive](goal). -/
lemma preliminary_spaceOrder_pos [Nonempty X] (w : X → ℕ) (hX : PreliminarySpace X w) :
    0 < spaceOrder w := by
  obtain ⟨x⟩ := ‹Nonempty X›
  rw [preliminary_spaceOrder_eq_sup w hX]
  exact (lt_add_one (pointOrder w x)).pos.trans_le
    (Ordinal.le_iSup (fun y ↦ pointOrder w y + 1) x)

-- @node: helper:preliminary-spaceRank-pos
/-- For a nonempty space, if [the weights satisfy the preliminary-space
assumptions](hyp:hX), then [the space rank is strictly positive](goal). -/
lemma preliminary_spaceRank_pos [Nonempty X] (w : X → ℕ) (hX : PreliminarySpace X w) :
    0 < spaceRank w := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have hpos : (0 : Ordinal.{u}) < (w x : Ordinal.{u}) := by
    exact_mod_cast hX.qualification.choose_spec.2 x
  exact hpos.trans_le ((show (w x : Ordinal.{u}) ≤ pointRank w x from
    le_add_left le_rfl).trans (Ordinal.le_iSup (pointRank w) x))

-- @node: helper:empty-spaceOrder
/-- If [the weights on an empty space satisfy the preliminary-space assumptions](hyp:hX),
then [the space order is zero](goal). -/
lemma empty_spaceOrder [IsEmpty X] (w : X → ℕ) (hX : PreliminarySpace X w) :
    spaceOrder w = 0 := by
  rw [preliminary_spaceOrder_eq_sup w hX]
  simp

-- @node: helper:empty-spaceRank
/-- For any natural-number weights on an empty space, [the space rank is zero](goal). -/
lemma empty_spaceRank [IsEmpty X] (w : X → ℕ) : spaceRank w = 0 := by
  simp [spaceRank]
end Papers.PedersenFellMooreRanks

