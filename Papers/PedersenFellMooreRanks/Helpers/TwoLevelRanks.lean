module
public import Papers.PedersenFellMooreRanks.Helpers.FiniteWeights

/-! # Two positive weight levels and a boundary point

For a preliminary space with weights one or two, a weight-one point approached by
weight-two points has point order one. The finite-weight upper bound then gives the
exact global order two and ordinal rank omega plus one. No separate nonemptiness
assumptions are needed: the boundary witness forces both weight levels to occur.
-/

@[expose] public section

universe u
namespace Papers.PedersenFellMooreRanks
open Set Ordinal Order
open scoped Topology Ordinal
variable {X : Type u} [TopologicalSpace X]

/-- If [a natural-number weight makes the topological space preliminary](hyp:hX) and
[every weight is either one or two](hyp:hw), then [the space order is at most two and
the space rank is at most omega plus one](goal). -/
lemma twoLevel_rank_bounds (w : X → ℕ) (hX : PreliminarySpace X w)
    (hw : ∀ x, w x = 1 ∨ w x = 2) :
    spaceOrder w ≤ 2 ∧ spaceRank w ≤ omega0 + 1 := by
  let v : Fin 2 → ℕ := fun i ↦ i.val + 1
  have hv : Assumptions.finite_weight_range w 2 v := by
    constructor
    · intro i j hij
      dsimp [v]
      exact Nat.add_lt_add_right hij 1
    · intro x
      rcases hw x with h | h
      · exact ⟨⟨0, by decide⟩, h.symm⟩
      · exact ⟨⟨1, by decide⟩, h.symm⟩
  simpa [v] using finiteWeight_rank_bounds w hX 2 v hv (by change 1 ≤ (2 : ℕ); omega)

/-- If [a natural-number weight makes the topological space preliminary](hyp:hX) and
[every weight is either one or two](hyp:hw), then [every point has order at most one](goal). -/
lemma twoLevel_pointOrder_le_one (w : X → ℕ) (hX : PreliminarySpace X w)
    (hw : ∀ x, w x = 1 ∨ w x = 2) (x : X) : pointOrder w x ≤ 1 := by
  have hp : pointOrder w x + 1 ≤ 2 := by
    calc
      _ ≤ ⨆ y, pointOrder w y + 1 := Ordinal.le_iSup _ x
      _ = spaceOrder w := (preliminary_spaceOrder_eq_sup w hX).symm
      _ ≤ 2 := (twoLevel_rank_bounds w hX hw).1
  have hp' : pointOrder w x + 1 ≤ (1 : Ordinal.{u}) + 1 := by simpa using hp
  exact Order.lt_add_one_iff.mp ((lt_add_one (pointOrder w x)).trans_le hp')

/-- If [a weighted topological space is preliminary](hyp:hX), [all weights are one or
two](hyp:hw), and a point [has weight one](hyp:hx) and [belongs to the closure of the
weight-two points](hyp:hboundary), then [that point has order one](goal). -/
lemma twoLevel_boundary_pointOrder (w : X → ℕ) (hX : PreliminarySpace X w)
    (hw : ∀ x, w x = 1 ∨ w x = 2) (x : X)
    (hx : w x = 1) (hboundary : x ∈ closure {y | w y = 2}) : pointOrder w x = 1 := by
  have hnloc : x ∉ localConstancyLocus w Set.univ := by
    rintro ⟨_, U, hU, hxU, hc⟩
    obtain ⟨y, hyU, hy2⟩ := mem_closure_iff.mp hboundary U hU hxU
    have heq := hc y ⟨hyU, mem_univ y⟩
    change w y = 2 at hy2
    omega
  have hnzero : pointOrder w x ≠ 0 := by
    intro ho
    have hs := mem_weightStratum_pointOrder w hX x
    rw [ho, weightStratum_eq_localConstancyLocus] at hs
    exact hnloc (by simpa [weightDerivative, OrdinalApprox.gfpApprox_zero] using hs)
  apply le_antisymm (twoLevel_pointOrder_le_one w hX hw x)
  simpa only [zero_add] using Order.add_one_le_of_lt (pos_iff_ne_zero.mpr hnzero)

/-- If [a weighted topological space is preliminary](hyp:hX), [all weights are one or
two](hyp:hw), and a point [has weight one](hyp:hx) and [belongs to the closure of the
weight-two points](hyp:hboundary), then [that point has rank omega plus one](goal). -/
lemma twoLevel_boundary_pointRank (w : X → ℕ) (hX : PreliminarySpace X w)
    (hw : ∀ x, w x = 1 ∨ w x = 2) (x : X)
    (hx : w x = 1) (hboundary : x ∈ closure {y | w y = 2}) :
    pointRank w x = omega0 + 1 := by
  rw [pointRank, twoLevel_boundary_pointOrder w hX hw x hx hboundary, hx]
  simp

/-- If [a weighted topological space is preliminary](hyp:hX), [all weights are one or
two](hyp:hw), and [a point has weight two](hyp:hx), then [that point has order zero](goal). -/
lemma twoLevel_maximum_pointOrder (w : X → ℕ) (hX : PreliminarySpace X w)
    (hw : ∀ x, w x = 1 ∨ w x = 2) (x : X) (hx : w x = 2) : pointOrder w x = 0 := by
  have hlc : x ∈ localConstancyLocus w Set.univ :=
    preliminary_maximum_mem_localConstancyLocus w hX Set.univ x (mem_univ x)
      (fun y _ ↦ by rcases hw y with hy | hy <;> omega)
  have hs : x ∈ weightStratum w 0 := by
    rw [weightStratum_eq_localConstancyLocus]
    simpa [weightDerivative, OrdinalApprox.gfpApprox_zero] using hlc
  obtain ⟨α, _, hα⟩ := preliminary_stratum_exists w hX x
  exact (hα _ (mem_weightStratum_pointOrder w hX x)).trans (hα _ hs).symm

-- keep: Preserve the verified public twoLevel_maximum_pointRank interface in TwoLevelRanks from the existing proof snapshot. It currently has no caller in this run; keeping its exact statement and proof maintains the reusable compatibility API requested for this formalization.
/-- If [a weighted topological space is preliminary](hyp:hX), [all weights are one or
two](hyp:hw), and [a point has weight two](hyp:hx), then [that point has rank two](goal). -/
lemma twoLevel_maximum_pointRank (w : X → ℕ) (hX : PreliminarySpace X w)
    (hw : ∀ x, w x = 1 ∨ w x = 2) (x : X) (hx : w x = 2) : pointRank w x = 2 := by
  rw [pointRank, twoLevel_maximum_pointOrder w hX hw x hx, hx]
  simp

/-- If [a weighted topological space is preliminary](hyp:hX), [all weights are one or
two](hyp:hw), and [some weight-one point belongs to the closure of the weight-two
points](hyp:hboundary), then [the space order is two and the space rank is omega plus
one](goal). -/
lemma twoLevel_spaceOrder_spaceRank (w : X → ℕ) (hX : PreliminarySpace X w)
    (hw : ∀ x, w x = 1 ∨ w x = 2)
    (hboundary : ∃ x, w x = 1 ∧ x ∈ closure {y | w y = 2}) :
    spaceOrder w = 2 ∧ spaceRank w = omega0 + 1 := by
  obtain ⟨x, hx, hcl⟩ := hboundary
  obtain ⟨ho, hr⟩ := twoLevel_rank_bounds w hX hw
  constructor
  · apply le_antisymm ho
    have hpoint := twoLevel_boundary_pointOrder w hX hw x hx hcl
    rw [preliminary_spaceOrder_eq_sup w hX]
    calc
      (2 : Ordinal.{u}) = pointOrder w x + 1 := by rw [hpoint]; exact one_add_one_eq_two.symm
      _ ≤ ⨆ y, pointOrder w y + 1 := Ordinal.le_iSup _ x
  · apply le_antisymm hr
    exact (twoLevel_boundary_pointRank w hX hw x hx hcl).symm.le.trans
      (Ordinal.le_iSup (pointRank w) x)

-- keep: Preserve the verified public twoLevel_spaceOrder_spaceRank_of_tendsto interface in TwoLevelRanks from the existing proof snapshot. It currently has no caller in this run; keeping its exact statement and proof maintains the reusable compatibility API requested for this formalization.
/-- If [a weighted topological space is preliminary](hyp:hX), [all weights are one or
two](hyp:hw), and [a point has weight one](hyp:hx), while [a sequence converges to that
point](hyp:hz) and [every term has weight two](hyp:hwz), then [the space order is two and
the space rank is omega plus one](goal). -/
lemma twoLevel_spaceOrder_spaceRank_of_tendsto (w : X → ℕ) (hX : PreliminarySpace X w)
    (hw : ∀ x, w x = 1 ∨ w x = 2) (x : X) (hx : w x = 1)
    (z : ℕ → X) (hz : Filter.Tendsto z Filter.atTop (𝓝 x)) (hwz : ∀ i, w (z i) = 2) :
    spaceOrder w = 2 ∧ spaceRank w = omega0 + 1 := by
  apply twoLevel_spaceOrder_spaceRank w hX hw
  exact ⟨x, hx, mem_closure_of_tendsto hz (Filter.Eventually.of_forall hwz)⟩

end Papers.PedersenFellMooreRanks
