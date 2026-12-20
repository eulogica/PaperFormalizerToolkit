module
public import Papers.PedersenFellMooreRanks.Helpers.WeightedRanks

/-! # GeneralWeightedRankFormulas

Full-scope paper-owned weighted-space proofs; no literature axiom is introduced.
-/
@[expose] public section

namespace Papers.PedersenFellMooreRanks
open Set Ordinal Order
universe u
variable {X : Type u} [TopologicalSpace X]
-- @node: helper:pointOrder-eq-of-mem-weightStratum
/-- If [the weighted space satisfies the preliminary-space assumptions](hyp:hX) and
[a point belongs to the weight stratum indexed by an ordinal](hyp:hx), then [its point
order equals that ordinal](goal). -/
lemma pointOrder_eq_of_mem_weightStratum (w : X → ℕ) (hX : PreliminarySpace X w)
    {x : X} {β : Ordinal.{u}} (hx : x ∈ weightStratum w β) :
    pointOrder w x = β := by
  obtain ⟨γ, _, hγ⟩ := preliminary_stratum_exists w hX x
  exact (hγ _ (mem_weightStratum_pointOrder w hX x)).trans (hγ _ hx).symm

-- @node: helper:preliminary-pointOrder-lt-spaceOrder
/-- If [the weighted space satisfies the preliminary-space assumptions](hyp:hX), then
[each point's order is strictly less than the space order](goal). -/
lemma preliminary_pointOrder_lt_spaceOrder (w : X → ℕ) (hX : PreliminarySpace X w) (x : X) :
    pointOrder w x < spaceOrder w := by
  rw [preliminary_spaceOrder_eq_sup w hX]
  exact (lt_add_one _).trans_le (Ordinal.le_iSup (fun y ↦ pointOrder w y + 1) x)

-- @node: helper:spaceRank-eq-omega-mul-of-limit
/-- If [the weighted space satisfies the preliminary-space assumptions](hyp:hX) and
[its space order is a nonzero limit ordinal](hyp:hlim), then [its space rank is the ordinal
product of the first infinite ordinal with its space order](goal). -/
lemma spaceRank_eq_omega_mul_of_limit (w : X → ℕ) (hX : PreliminarySpace X w)
    (hlim : IsSuccLimit (spaceOrder w)) : spaceRank w = omega0 * spaceOrder w := by
  apply le_antisymm (spaceRank_le_omega_order w hX).1
  apply (Ordinal.mul_le_iff_of_isSuccLimit hlim).mpr
  intro β hβ
  rw [preliminary_spaceOrder_eq_sup w hX] at hβ
  obtain ⟨x, hx⟩ := Ordinal.lt_iSup_iff.mp hβ
  have ho : β ≤ pointOrder w x := lt_add_one_iff.mp hx
  calc
    omega0 * β ≤ omega0 * pointOrder w x := mul_le_mul_right ho _
    _ ≤ pointRank w x := le_self_add
    _ ≤ spaceRank w := Ordinal.le_iSup _ x

-- @node: helper:spaceRank-eq-last-stratum-formula
/-- If [the weighted space satisfies the preliminary-space assumptions](hyp:hX) and
[its space order is the successor of an ordinal β](hyp:horder), then [its space rank is
the ordinal product ωβ plus the supremum of the weights on the β-th stratum](goal). -/
lemma spaceRank_eq_last_stratum_formula (w : X → ℕ) (hX : PreliminarySpace X w)
    (β : Ordinal.{u}) (horder : spaceOrder w = β + 1) :
    spaceRank w = omega0 * β +
      ⨆ x : ↥(weightStratum w β), (w x.1 : Ordinal.{u}) := by
  classical
  have hle (x : X) : pointOrder w x ≤ β :=
    lt_add_one_iff.mp ((preliminary_pointOrder_lt_spaceOrder w hX x).trans_eq horder)
  have hnonempty : Nonempty ↥(weightStratum w β) := by
    have hβ : β < ⨆ x, pointOrder w x + 1 := by
      rw [← preliminary_spaceOrder_eq_sup w hX, horder]
      exact lt_add_one β
    obtain ⟨x, hx⟩ := Ordinal.lt_iSup_iff.mp hβ
    have heq : pointOrder w x = β := le_antisymm (hle x) (lt_add_one_iff.mp hx)
    refine ⟨⟨x, ?_⟩⟩
    rw [← heq]
    exact mem_weightStratum_pointOrder w hX x
  let := hnonempty
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro x
    by_cases hx : pointOrder w x < β
    · calc
        pointRank w x ≤ omega0 * (pointOrder w x + 1) := by
          rw [pointRank, mul_add_one]
          exact ((add_lt_add_iff_left _).mpr (natCast_lt_omega0 (w x))).le
        _ ≤ omega0 * β := mul_le_mul_right (add_one_le_of_lt hx) _
        _ ≤ _ := le_self_add
    · have heq : pointOrder w x = β := le_antisymm (hle x) (not_lt.mp hx)
      have hxstr : x ∈ weightStratum w β := by
        rw [← heq]
        exact mem_weightStratum_pointOrder w hX x
      change omega0 * pointOrder w x + (w x : Ordinal.{u}) ≤ _
      rw [heq]
      exact add_le_add le_rfl (Ordinal.le_iSup (fun y : ↥(weightStratum w β) ↦
        (w y.1 : Ordinal.{u})) ⟨x, hxstr⟩)
  · rw [Ordinal.add_iSup]
    apply Ordinal.iSup_le
    intro x
    have hx := pointOrder_eq_of_mem_weightStratum w hX x.2
    calc
      omega0 * β + (w x.1 : Ordinal.{u}) = pointRank w x.1 := by rw [pointRank, hx]
      _ ≤ spaceRank w := Ordinal.le_iSup _ x.1
end Papers.PedersenFellMooreRanks




namespace Papers.PedersenFellMooreRanks
open Set Ordinal Order
universe u
variable {X : Type u} [TopologicalSpace X]
-- @node: helper:spaceRank-le-omega-mul-iff-spaceOrder-le
/-- If [the weighted space satisfies the preliminary-space assumptions](hyp:hX), then
[its space rank is at most the ordinal product ωα if and only if its space order is at
most α](goal). -/
lemma spaceRank_le_omega_mul_iff_spaceOrder_le (w : X → ℕ) (hX : PreliminarySpace X w)
    (α : Ordinal.{u}) : spaceRank w ≤ omega0 * α ↔ spaceOrder w ≤ α := by
  constructor
  · intro hr
    rw [preliminary_spaceOrder_eq_sup w hX]
    apply Ordinal.iSup_le
    intro x
    apply add_one_le_of_lt
    by_contra hn
    have hα : α ≤ pointOrder w x := not_lt.mp hn
    have hpos := hX.qualification.choose_spec.2 x
    have hx : omega0 * pointOrder w x + 1 ≤ pointRank w x := by
      apply add_le_add le_rfl
      exact_mod_cast hpos
    have hcontr : omega0 * α < omega0 * α :=
      ((mul_le_mul_right hα omega0).trans_lt (lt_add_one _)).trans_le
        (hx.trans ((Ordinal.le_iSup _ x).trans hr))
    exact (lt_irrefl _) hcontr
  · intro ho
    exact (spaceRank_le_omega_order w hX).1.trans (mul_le_mul_right ho _)

-- @node: helper:spaceOrder-eq-of-spaceRank-eq
/-- If [the first weighted space satisfies the preliminary-space assumptions](hyp:hX),
[the second does too](hyp:hY), and [their space ranks agree](hyp:hr), then [their space
orders agree](goal). -/
lemma spaceOrder_eq_of_spaceRank_eq
    {Y : Type u} [TopologicalSpace Y] (w : X → ℕ) (v : Y → ℕ)
    (hX : PreliminarySpace X w) (hY : PreliminarySpace Y v)
    (hr : spaceRank w = spaceRank v) : spaceOrder w = spaceOrder v := by
  apply le_antisymm
  · apply (spaceRank_le_omega_mul_iff_spaceOrder_le w hX (spaceOrder v)).mp
    rw [hr]
    exact (spaceRank_le_omega_order v hY).1
  · apply (spaceRank_le_omega_mul_iff_spaceOrder_le v hY (spaceOrder w)).mp
    rw [← hr]
    exact (spaceRank_le_omega_order w hX).1
end Papers.PedersenFellMooreRanks


namespace Papers.PedersenFellMooreRanks
open Set Ordinal
universe u
variable {X : Type u} [TopologicalSpace X]
-- @node: helper:last-stratum-weight-sup-eq-value-sup
/-- For any weight stratum, [the ordinal supremum of its point weights equals the ordinal
supremum of the natural-number values attained by those weights](goal). -/
lemma last_stratum_weight_sup_eq_value_sup (w : X → ℕ) (β : Ordinal.{u}) :
    (⨆ x : ↥(weightStratum w β), (w x.1 : Ordinal.{u})) =
      ⨆ n : ℕ, ⨆ _ : ∃ x ∈ weightStratum w β, w x = n, (n : Ordinal.{u}) := by
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro x
    have hm : ∃ y ∈ weightStratum w β, w y = w x.1 := ⟨x.1, x.2, rfl⟩
    have ho := Ordinal.le_iSup (fun n : ℕ ↦
      ⨆ _ : ∃ y ∈ weightStratum w β, w y = n, (n : Ordinal.{u})) (w x.1)
    simpa only [ciSup_pos hm] using ho
  · apply Ordinal.iSup_le
    intro n
    apply Ordinal.iSup_le
    rintro ⟨x, hx, hwx⟩
    rw [← hwx]
    exact Ordinal.le_iSup (fun y : ↥(weightStratum w β) ↦ (w y.1 : Ordinal.{u})) ⟨x, hx⟩

-- @node: helper:spaceRank-eq-successor-value-sup
/-- If [the weighted space satisfies the preliminary-space assumptions](hyp:hX) and
[its space order is the successor of β](hyp:horder), then [its space rank is the ordinal
product ωβ plus the ordinal supremum of the natural-number weight values attained on the
β-th stratum](goal). -/
lemma spaceRank_eq_successor_value_sup (w : X → ℕ) (hX : PreliminarySpace X w)
    (β : Ordinal.{u}) (horder : spaceOrder w = β + 1) :
    spaceRank w = omega0 * β +
      ⨆ n : ℕ, ⨆ _ : ∃ x ∈ weightStratum w β, w x = n, (n : Ordinal.{u}) := by
  rw [spaceRank_eq_last_stratum_formula w hX β horder,
    last_stratum_weight_sup_eq_value_sup]
end Papers.PedersenFellMooreRanks

