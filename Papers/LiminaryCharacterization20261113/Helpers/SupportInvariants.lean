module

public import Papers.LiminaryCharacterization20261113.Helpers.WeightedEquivalence

/-! # Ordinal invariants under the weighted support correspondence -/

public section

universe u

namespace Papers.LiminaryCharacterization20261113

open Set

variable {X Z : Type u} [TopologicalSpace X] [TopologicalSpace Z]

/-- If a homeomorphism between the positive supports of two weights [preserves the weight
at every point](hyp:he), then [the two weights have equal space ranks](goal). -/
-- @node: spaceRank_eq_of_support_homeomorph
lemma spaceRank_eq_of_support_homeomorph (w : X → ℕ∞) (v : Z → ℕ∞)
    (e : Function.support v ≃ₜ Function.support w)
    (he : ∀ z, v z.1 = w (e z).1) : spaceRank v = spaceRank w := by
  have hv : (fun z : Function.support v ↦ v z.1) =
      (fun x : Function.support w ↦ w x.1) ∘ e := funext he
  have hr (z : Function.support v) :
      pointRank (fun y : Function.support v ↦ v y.1) z =
        pointRank (fun x : Function.support w ↦ w x.1) (e z) := by
    rw [hv, pointRank_homeomorph]
  change (⨆ z : Function.support v, pointRank (fun y ↦ v y.1) z) =
    ⨆ x : Function.support w, pointRank (fun y ↦ w y.1) x
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro z
    exact (hr z).le.trans (Ordinal.le_iSup _ (e z))
  · apply Ordinal.iSup_le
    intro x
    have h := hr (e.symm x)
    rw [e.apply_symm_apply] at h
    exact h.symm.le.trans (Ordinal.le_iSup _ (e.symm x))

/-- If a homeomorphism between the positive supports of two weights [preserves the weight
at every point](hyp:he), then [the two weights have equal space lengths](goal).

This includes the case where no derivative stage is empty. -/
-- @node: spaceLength_eq_of_support_homeomorph
lemma spaceLength_eq_of_support_homeomorph (w : X → ℕ∞) (v : Z → ℕ∞)
    (e : Function.support v ≃ₜ Function.support w)
    (he : ∀ z, v z.1 = w (e z).1) : spaceLength v = spaceLength w := by
  have hv : (fun z : Function.support v ↦ v z.1) =
      (fun x : Function.support w ↦ w x.1) ∘ e := funext he
  unfold spaceLength
  congr 1
  ext α
  change weightDerivative (fun z : Function.support v ↦ v z.1) α = ∅ ↔
    weightDerivative (fun x : Function.support w ↦ w x.1) α = ∅
  rw [hv, weightDerivative_homeomorph_preimage]
  constructor
  · intro h
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hz : e.symm x ∈ e ⁻¹'
        weightDerivative (fun y : Function.support w ↦ w y.1) α := by
      simpa using hx
    rw [h] at hz
    exact hz
  · intro h
    rw [h, Set.preimage_empty]

end Papers.LiminaryCharacterization20261113
