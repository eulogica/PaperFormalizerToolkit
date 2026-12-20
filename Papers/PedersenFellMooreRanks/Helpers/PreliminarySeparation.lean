module

public import Papers.PedersenFellMooreRanks.Helpers.WeightedSpaces
/-!
# Separation forced by a positive finite weight

A specialization would make a constant sequence converge to two different points. The
weight inequality would then bound the sum of two positive finite weights by the first weight.
Consequently every preliminary weighted space is T1, even when it is not Hausdorff.
-/

@[expose] public section

namespace Papers.PedersenFellMooreRanks
open Set Filter
open scoped Topology
/-- If [X with its natural-number-valued weight w is a preliminary weighted space](hyp:hX),
then [every singleton in X is closed](goal). -/
theorem preliminarySpace_t1Space {X : Type*} [TopologicalSpace X]
    (w : X → ℕ) (hX : PreliminarySpace X w) : T1Space X := by
  classical
  obtain ⟨F, hw, hpos⟩ := hX.qualification
  apply t1Space_iff_specializes_imp_eq.mpr
  intro x y hxy
  by_contra hne
  let z : ℕ → X := fun _ ↦ x
  have hx : x ∈ sequenceLimits X z := tendsto_const_nhds
  have hy : y ∈ sequenceLimits X z :=
    (show Tendsto z atTop (𝓝 x) from tendsto_const_nhds).mono_right hxy
  let a : sequenceLimits X z := ⟨x, hx⟩
  let b : sequenceLimits X z := ⟨y, hy⟩
  have hab : a ≠ b := fun h ↦ hne (congrArg Subtype.val h)
  have hp : (w x : ℕ∞) + (w y : ℕ∞) ≤
      finiteSubsum X (fun t ↦ (w t : ℕ∞)) (sequenceLimits X z) := by
    have h := le_iSup (fun E : Finset (sequenceLimits X z) ↦
      ∑ t ∈ E, (w t.1 : ℕ∞)) ({a, b} : Finset (sequenceLimits X z))
    simpa only [Finset.sum_pair hab, finiteSubsum, a, b] using h
  have hi := hp.trans (hw.inequality z)
  have hc : liminf ((fun t ↦ (w t : ℕ∞)) ∘ z) atTop = (w x : ℕ∞) := by
    simp [z, Function.comp_def]
  rw [hc] at hi
  have hn : w x + w y ≤ w x := by exact_mod_cast hi
  have hpy := hpos y
  omega
end Papers.PedersenFellMooreRanks
