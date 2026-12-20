module
public import Papers.PedersenFellMooreRanks.Helpers.FiniteWeightFiltration

/-! # Ordinal ranks from the final finite derivative layer

Paper-owned proof helpers for the first-family Pedersen rank. No literature axiom is introduced.
-/

@[expose] public section

universe u

namespace Papers.PedersenFellMooreRanks
open Ordinal Set
variable {X : Type u} [TopologicalSpace X]

/-- If [the weight derivative at stage m + 1 is empty](hyp:hempty) and [the derivative at
stage m is nonempty](hyp:hlast), [the order of the whole space is exactly m + 1](goal). -/
lemma spaceOrder_eq_of_last_nonempty_finite_derivative (w : X → ℕ) (m : ℕ)
    (hempty : weightDerivative w ((m + 1 : ℕ) : Ordinal.{u}) = ∅)
    (hlast : (weightDerivative w (m : Ordinal.{u})).Nonempty) :
    spaceOrder w = ((m + 1 : ℕ) : Ordinal.{u}) := by
  apply le_antisymm
  · exact csInf_le' hempty
  · apply le_csInf ⟨((m + 1 : ℕ) : Ordinal.{u}), hempty⟩
    intro α hα
    by_contra hn
    have hαm : α ≤ (m : Ordinal.{u}) :=
      Order.lt_add_one_iff.mp (by simpa only [Nat.cast_add, Nat.cast_one] using lt_of_not_ge hn)
    obtain ⟨x, hx⟩ := hlast
    have hmem := weightDerivative_antitone w hαm hx
    rw [hα] at hmem
    exact Set.notMem_empty x hmem

/-- If [the weight derivative at stage m + 1 is empty](hyp:hempty), [the order of every point
is at most m](goal). -/
lemma pointOrder_le_of_empty_finite_derivative (w : X → ℕ) (m : ℕ)
    (hempty : weightDerivative w ((m + 1 : ℕ) : Ordinal.{u}) = ∅) (x : X) :
    pointOrder w x ≤ (m : Ordinal.{u}) := by
  obtain ⟨β, hβ, hxβ⟩ := exists_stratum_of_notMem_derivative w x
    ((m + 1 : ℕ) : Ordinal.{u}) (by rw [hempty]; exact Set.notMem_empty x)
  rw [pointOrder_eq_of_mem_stratum w x β hxβ]
  exact Order.lt_add_one_iff.mp (by simpa only [Nat.cast_add, Nat.cast_one] using hβ)

/-- If [all point orders are at most m](hyp:horder), [all points of order m have weight at
most k](hyp:hlast), and [some point has order m and weight k](hyp:hattain), [the rank of the
space is the ordinal ω multiplied on the right by m, followed by addition of k](goal). -/
lemma spaceRank_eq_of_last_finite_order (w : X → ℕ) (m k : ℕ)
    (horder : ∀ x, pointOrder w x ≤ (m : Ordinal.{u}))
    (hlast : ∀ x, pointOrder w x = (m : Ordinal.{u}) → w x ≤ k)
    (hattain : ∃ x, pointOrder w x = (m : Ordinal.{u}) ∧ w x = k) :
    spaceRank w = omega0 * (m : Ordinal.{u}) + (k : Ordinal.{u}) := by
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro x
    by_cases hlt : pointOrder w x < (m : Ordinal.{u})
    · calc
        pointRank w x ≤ omega0 * (pointOrder w x + 1) := by
          rw [pointRank, mul_add_one]
          exact ((add_lt_add_iff_left _).2 (natCast_lt_omega0 (w x))).le
        _ ≤ omega0 * (m : Ordinal.{u}) :=
          mul_le_mul_right (Order.add_one_le_of_lt hlt) _
        _ ≤ _ := le_self_add
    · have hx : pointOrder w x = (m : Ordinal.{u}) :=
        le_antisymm (horder x) (le_of_not_gt hlt)
      rw [pointRank, hx]
      have hweight : (w x : Ordinal.{u}) ≤ (k : Ordinal.{u}) := by
        exact_mod_cast hlast x hx
      exact add_le_add_right hweight _
  · obtain ⟨x, hx, hw⟩ := hattain
    have hle : pointRank w x ≤ spaceRank w := Ordinal.le_iSup (pointRank w) x
    rwa [pointRank, hx, hw] at hle

end Papers.PedersenFellMooreRanks
