module

public import Papers.LiminaryCharacterization20261113.Helpers.WeightedRestriction

/-! # Point invariants under weighted homeomorphisms and open restriction -/

public section

universe u

namespace Papers.LiminaryCharacterization20261113

open Set

variable {X Z : Type u} [TopologicalSpace X] [TopologicalSpace Z]

-- @node: weightDerivative_homeomorph_preimage
/-- [Transporting an extended natural-number weight along a homeomorphism makes its
weighted derivative at every ordinal stage equal to the inverse image of the original
weighted derivative at that stage](goal). -/
lemma weightDerivative_homeomorph_preimage (w : X → ℕ∞) (e : Z ≃ₜ X)
    (α : Ordinal.{u}) : weightDerivative (w ∘ e) α = e ⁻¹' weightDerivative w α := by
  apply Set.Subset.antisymm
  · exact weightDerivative_pullback_subset w e e.continuous α
  · intro z hz
    have h := weightDerivative_pullback_subset (w ∘ e) e.symm e.symm.continuous α
    have heq : (w ∘ e) ∘ e.symm = w := by funext x; simp
    rw [heq] at h
    simpa using h hz

-- @node: weightStratum_homeomorph_preimage
/-- [Transporting an extended natural-number weight along a homeomorphism makes each
weighted stratum equal to the inverse image of the original stratum at the same ordinal
stage](goal). -/
lemma weightStratum_homeomorph_preimage (w : X → ℕ∞) (e : Z ≃ₜ X)
    (α : Ordinal.{u}) : weightStratum (w ∘ e) α = e ⁻¹' weightStratum w α := by
  simp only [weightStratum, weightDerivative_homeomorph_preimage]
  rfl

-- @node: pointOrder_homeomorph
/-- [A point's order for a weight transported along a homeomorphism equals the order of
its image for the original weight](goal). -/
lemma pointOrder_homeomorph (w : X → ℕ∞) (e : Z ≃ₜ X) (z : Z) :
    pointOrder (w ∘ e) z = pointOrder w (e z) := by
  unfold pointOrder
  congr 1
  ext α
  change z ∈ weightStratum (w ∘ e) α ↔ e z ∈ weightStratum w α
  rw [weightStratum_homeomorph_preimage]
  rfl

-- @node: pointRank_homeomorph
/-- [A point's rank for a weight transported along a homeomorphism equals the rank of
its image for the original weight](goal). -/
lemma pointRank_homeomorph (w : X → ℕ∞) (e : Z ≃ₜ X) (z : Z) :
    pointRank (w ∘ e) z = pointRank w (e z) := by
  simp only [pointRank, pointOrder_homeomorph, Function.comp_apply]

-- @node: pointOrder_open_restriction
/-- If [a subset of a weighted topological space is open](hyp:hU), [the order of each point
in that subset, computed using the restricted weight and subspace topology, equals its
order in the whole space](goal). -/
lemma pointOrder_open_restriction (w : X → ℕ∞) (U : Set X) (hU : IsOpen U) (x : U) :
    pointOrder (fun y : U ↦ w y.1) x = pointOrder w x.1 := by
  unfold pointOrder
  congr 1
  ext α
  change x ∈ weightStratum (fun y : U ↦ w y.1) α ↔ x.1 ∈ weightStratum w α
  rw [weightStratum_open_preimage w U hU]
  rfl

-- @node: pointRank_open_restriction
/-- If [a subset of a weighted topological space is open](hyp:hU), [the rank of each point
in that subset, computed using the restricted weight and subspace topology, equals its
rank in the whole space](goal). -/
lemma pointRank_open_restriction (w : X → ℕ∞) (U : Set X) (hU : IsOpen U) (x : U) :
    pointRank (fun y : U ↦ w y.1) x = pointRank w x.1 := by
  simp only [pointRank, pointOrder_open_restriction w U hU]

-- @node: global_invariants_continuous_pullback_le
/-- If [a map into a weighted topological space is continuous](hyp:hf) and [some ordinal
stage of the original weighted derivative is empty](hyp:hex), [both the space length and
the space rank for the pulled-back weight are at most the corresponding invariants for
the original weight](goal). -/
lemma global_invariants_continuous_pullback_le (w : X → ℕ∞) (f : Z → X)
    (hf : Continuous f) (hex : ∃ α : Ordinal.{u}, weightDerivative w α = ∅) :
    spaceLength (w ∘ f) ≤ spaceLength w ∧ spaceRank (w ∘ f) ≤ spaceRank w := by
  let v : Function.support w → ℕ∞ := fun x ↦ w x.1
  let g : Function.support (w ∘ f) → Function.support w := fun z ↦ ⟨f z.1, z.2⟩
  have hg : Continuous g := by fun_prop
  have hvex : ∃ α : Ordinal.{u}, weightDerivative v α = ∅ :=
    support_derivative_exhausts w hex
  constructor
  · have hmem : weightDerivative v (spaceLength w) = ∅ := csInf_mem hvex
    apply csInf_le'
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    have h := weightDerivative_pullback_subset v g hg (spaceLength w) hz
    simp [hmem] at h
  · apply Ordinal.iSup_le
    intro z
    exact (pointRank_pullback_le v g hg hvex z).trans (Ordinal.le_iSup _ (g z))

end Papers.LiminaryCharacterization20261113
