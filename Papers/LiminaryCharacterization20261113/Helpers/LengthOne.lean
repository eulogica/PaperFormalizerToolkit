module

public import Papers.LiminaryCharacterization20261113.Helpers.WeightedRestriction

/-! # Length one and local constancy of a fully supported weight -/

public section

universe u

namespace Papers.LiminaryCharacterization20261113

open Set
open scoped Topology

variable {X : Type u} [TopologicalSpace X]

/-- [The first weight derivative is empty if and only if the weight is locally
constant](goal). -/
-- @node: weightDerivative_one_eq_empty_iff
lemma weightDerivative_one_eq_empty_iff (w : X → ℕ∞) :
    weightDerivative w 1 = ∅ ↔ IsLocallyConstant w := by
  rw [show (1 : Ordinal.{u}) = 0 + 1 by simp, weightDerivative_succ,
    weightDerivative_zero]
  constructor
  · intro h
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have hx : x ∈ localConstancyLocus w Set.univ := by
      by_contra hx
      have : x ∈ Set.univ \ localConstancyLocus w Set.univ := ⟨Set.mem_univ x, hx⟩
      rw [h] at this
      exact this
    simpa [localConstancyLocus] using hx.2
  · intro h
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact hx.2 ⟨Set.mem_univ x, by simpa using h.eventually_eq x⟩

/-- If [the weight is strictly positive at every point](hyp:hw) and [some ordinal
weight derivative is empty](hyp:hex), then [its space length is one if and only if
the space is nonempty and the weight is locally constant](goal). -/
-- @node: spaceLength_eq_one_iff
lemma spaceLength_eq_one_iff (w : X → ℕ∞) (hw : FullySupportedWeight w)
    (hex : ∃ α : Ordinal.{u}, weightDerivative w α = ∅) :
    spaceLength w = 1 ↔ Nonempty X ∧ IsLocallyConstant w := by
  classical
  have hs : Function.support w = Set.univ := by
    ext x
    exact iff_of_true (ne_of_gt (hw x)) (Set.mem_univ x)
  have hopen : IsOpen (Function.support w) := hs ▸ isOpen_univ
  have hmem : weightDerivative (fun x : Function.support w ↦ w x.1)
      (spaceLength w) = ∅ := csInf_mem (support_derivative_exhausts w hex)
  have hpos (hn : Nonempty X) : 0 < spaceLength w := by
    apply bot_lt_iff_ne_bot.mpr
    intro hz
    obtain ⟨x⟩ := hn
    have hx : (⟨x, ne_of_gt (hw x)⟩ : Function.support w) ∈
        weightDerivative (fun y : Function.support w ↦ w y.1) 0 := by
      rw [weightDerivative_zero]
      exact Set.mem_univ _
    change spaceLength w = 0 at hz
    rw [hz, weightDerivative_zero] at hmem
    rw [weightDerivative_zero, hmem] at hx
    exact hx
  constructor
  · intro h
    have hn : Nonempty X := by
      by_contra hn
      have hz : spaceLength w ≤ 0 := by
        apply csInf_le'
        change weightDerivative (fun x : Function.support w ↦ w x.1) 0 = ∅
        rw [weightDerivative_zero]
        exact Set.eq_empty_iff_forall_notMem.mpr (fun x _ ↦ hn ⟨x.1⟩)
      rw [h] at hz
      exact (not_le_of_gt (zero_lt_one : (0 : Ordinal.{u}) < 1)) hz
    refine ⟨hn, (weightDerivative_one_eq_empty_iff w).mp ?_⟩
    rw [h, weightDerivative_open_preimage w _ hopen] at hmem
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hx' : (⟨x, ne_of_gt (hw x)⟩ : Function.support w) ∈
        Subtype.val ⁻¹' weightDerivative w 1 := hx
    rw [hmem] at hx'
    exact hx'
  · rintro ⟨hn, hlc⟩
    apply le_antisymm
    · apply csInf_le'
      change weightDerivative (fun x : Function.support w ↦ w x.1) 1 = ∅
      rw [weightDerivative_open_preimage w _ hopen,
        (weightDerivative_one_eq_empty_iff w).mpr hlc, Set.preimage_empty]
    · exact Order.one_le_iff_pos.mpr (hpos hn)

end Papers.LiminaryCharacterization20261113
