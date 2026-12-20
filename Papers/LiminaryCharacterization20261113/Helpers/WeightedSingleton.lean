module

public import Papers.LiminaryCharacterization20261113.Helpers.WeightedLastStratum

/-! # Ordinal invariants determined by a singleton last derivative

A singleton derivative disappears at the next step. For a positive weight this
determines the length, the surviving point's order, and the global rank.
-/

public section

universe u

namespace Papers.LiminaryCharacterization20261113

open Set

variable {X : Type u} [TopologicalSpace X]

/-- If [the weighted derivative at stage α consists only of x](hyp:hD), then
[the weighted derivative at stage α plus one is empty](goal). -/
-- @node: weightDerivative_succ_eq_empty_of_singleton
lemma weightDerivative_succ_eq_empty_of_singleton (w : X → ℕ∞)
    (α : Ordinal.{u}) (x : X) (hD : weightDerivative w α = {x}) :
    weightDerivative w (α + 1) = ∅ := by
  rw [weightDerivative_succ]
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro y hy
  apply hy.2
  apply (localConstancyLocus_iff w _ y).mpr
  refine ⟨hy.1, Set.univ, isOpen_univ, Set.mem_univ y, ?_⟩
  intro z hz
  have hyx : y = x := Set.mem_singleton_iff.mp (hD ▸ hy.1)
  have hzx : z = x := Set.mem_singleton_iff.mp (hD ▸ hz.2)
  rw [hyx, hzx]

/-- If [the weighted derivative at stage α consists only of x](hyp:hD), then
[the weighted stratum at stage α also consists only of x](goal). -/
-- @node: weightStratum_eq_singleton_of_derivative
lemma weightStratum_eq_singleton_of_derivative (w : X → ℕ∞)
    (α : Ordinal.{u}) (x : X) (hD : weightDerivative w α = {x}) :
    weightStratum w α = {x} := by
  rw [weightStratum, weightDerivative_succ_eq_empty_of_singleton w α x hD,
    Set.sdiff_empty, hD]

/-- If [the weighted derivative at stage α consists only of x](hyp:hD), then
[the order of x for this weight is exactly α](goal). -/
-- @node: pointOrder_eq_of_singleton_derivative
lemma pointOrder_eq_of_singleton_derivative (w : X → ℕ∞)
    (α : Ordinal.{u}) (x : X) (hD : weightDerivative w α = {x}) :
    pointOrder w x = α := by
  apply pointOrder_eq_of_mem_stratum
  rw [weightStratum_eq_singleton_of_derivative w α x hD]
  exact Set.mem_singleton x

/-- If [the weight is positive at every point](hyp:hw) and
[the weighted derivative at stage α consists only of x](hyp:hD), then
[the weighted space has length α plus one](goal). -/
-- @node: spaceLength_eq_of_singleton_derivative
lemma spaceLength_eq_of_singleton_derivative (w : X → ℕ∞) (hw : ∀ y, 0 < w y)
    (α : Ordinal.{u}) (x : X) (hD : weightDerivative w α = {x}) :
    spaceLength w = α + 1 := by
  have hs : Function.support w = Set.univ := by
    ext y
    exact iff_of_true (ne_of_gt (hw y)) (Set.mem_univ y)
  have ho : IsOpen (Function.support w) := hs ▸ isOpen_univ
  have hempty := weightDerivative_succ_eq_empty_of_singleton w α x hD
  have hex : ∃ β : Ordinal.{u},
      weightDerivative (fun y : Function.support w ↦ w y.1) β = ∅ := by
    refine ⟨α + 1, ?_⟩
    rw [weightDerivative_open_preimage w _ ho, hempty, Set.preimage_empty]
  apply le_antisymm
  · apply csInf_le'
    change weightDerivative (fun y : Function.support w ↦ w y.1) (α + 1) = ∅
    rw [weightDerivative_open_preimage w _ ho, hempty, Set.preimage_empty]
  · apply le_csInf hex
    intro β hβ
    apply Order.add_one_le_of_lt
    by_contra hnot
    have hle : β ≤ α := le_of_not_gt hnot
    have hx : x ∈ weightDerivative w β :=
      weightDerivative_antitone w hle (hD.symm ▸ Set.mem_singleton x)
    have hx' : (⟨x, ne_of_gt (hw x)⟩ : Function.support w) ∈
        weightDerivative (fun y : Function.support w ↦ w y.1) β := by
      rw [weightDerivative_open_preimage w _ ho]
      exact hx
    exact (Set.eq_empty_iff_forall_notMem.mp hβ) _ hx'

/-- If [the weight is positive at every point](hyp:hw) and
[the weighted derivative at stage α consists only of x](hyp:hD), then
[the space rank is ω times α plus the natural-number value of the weight at x,
using ordinal arithmetic](goal).

The natural-number value of an infinite weight is zero by convention. -/
-- @node: spaceRank_eq_of_singleton_derivative
lemma spaceRank_eq_of_singleton_derivative (w : X → ℕ∞) (hw : ∀ y, 0 < w y)
    (α : Ordinal.{u}) (x : X) (hD : weightDerivative w α = {x}) :
    spaceRank w = omegaMul α + ((w x).toNat : Ordinal.{u}) := by
  have hempty := weightDerivative_succ_eq_empty_of_singleton w α x hD
  have hlen := spaceLength_eq_of_singleton_derivative w hw α x hD
  rw [spaceRank_eq_lastStratumRank_of_exhausts w hw ⟨α + 1, hempty⟩ α hlen]
  have hstratum := weightStratum_eq_singleton_of_derivative w α x hD
  have hx : x ∈ weightStratum w α := hstratum.symm ▸ Set.mem_singleton x
  unfold lastStratumRank
  congr 1
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro y
    have hy : y.1 = x := Set.mem_singleton_iff.mp (hstratum ▸ y.2)
    rw [hy]
  · exact Ordinal.le_iSup _ (⟨x, hx⟩ : weightStratum w α)

end Papers.LiminaryCharacterization20261113
