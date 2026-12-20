module

public import Papers.LiminaryCharacterization20261113.Helpers.WeightedSpaces

/-! # Separation forced by a finite positive weight

A constant sequence cannot have a second limit of positive weight when its value has
finite weight. This also separates points in any finite positive part of a weighted space.
-/

public section

universe u

namespace Papers.LiminaryCharacterization20261113

open Set Filter
open scoped Topology

variable {X : Type u} [TopologicalSpace X]

/-- If [the weight satisfies the sequence-limit sum inequality](hyp:hw),
[x has finite weight](hyp:hx), [y has positive weight](hyp:hy), and
[the constant sequence at x converges to y](hyp:hxy), then [x equals y](goal). -/
-- @node: eq_of_weight_tendsto_const
lemma eq_of_weight_tendsto_const (w : X → ℕ∞) (hw : WeightInequality w)
    {x y : X} (hx : w x ≠ ⊤) (hy : 0 < w y)
    (hxy : Tendsto (fun _ : ℕ ↦ x) atTop (𝓝 y)) : x = y := by
  classical
  by_contra hne
  let z : ℕ → X := fun _ ↦ x
  let a : sequenceLimits z := ⟨x, tendsto_const_nhds⟩
  let b : sequenceLimits z := ⟨y, hxy⟩
  have hab : a ≠ b := fun h ↦ hne (congrArg Subtype.val h)
  have hpair : w x + w y ≤ finiteSubsum w (sequenceLimits z) := by
    simpa [finiteSubsum, Finset.sum_insert, hab, a, b] using
      (le_iSup (fun E : Finset (sequenceLimits z) ↦ ∑ t ∈ E, w t.1) {a, b})
  have hle : w x + w y ≤ w x := by
    simpa [z, Function.comp_def] using hpair.trans (hw z)
  have hlt : w x < w x + w y := by
    simpa only [add_zero] using (ENat.add_lt_add_iff_left hx).mpr hy
  exact (not_le_of_gt hlt) hle

/-- If [the weight satisfies the sequence-limit sum inequality](hyp:hw),
[its value is finite at every point of Y](hyp:hfinite), and
[its value is positive at every point of Y](hyp:hpositive), then
[distinct points of Y can be distinguished by an open set in Y](goal). -/
-- @node: t0Space_subset_of_weight
lemma t0Space_subset_of_weight (w : X → ℕ∞) (hw : WeightInequality w) (Y : Set X)
    (hfinite : ∀ x ∈ Y, w x ≠ ⊤) (hpositive : ∀ x ∈ Y, 0 < w x) : T0Space Y := by
  constructor
  intro x y hxy
  apply Subtype.ext
  apply eq_of_weight_tendsto_const w hw (hfinite x.1 x.2) (hpositive y.1 y.2)
  have hconst : Tendsto (fun _ : ℕ ↦ x) atTop (𝓝 y) := by
    rw [← hxy.nhds_eq]
    exact tendsto_const_nhds
  exact (continuous_subtype_val.tendsto y).comp hconst

end Papers.LiminaryCharacterization20261113
