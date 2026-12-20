module
public import Papers.PedersenFellMooreRanks.Helpers.Derivatives

/-!
# Weighted rank invariance under homeomorphisms
-/

@[expose] public section

universe u

namespace Papers.PedersenFellMooreRanks

open Set Ordinal
open scoped Topology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

-- @node: helper:local-constancy-homeomorphism
/-- For a homeomorphism e, a natural-number weight w on its target, and a subset S of that target,
[the local constancy locus of the transported weight on the inverse image of S is the inverse
image of the local constancy locus of w on S](goal). -/
lemma localConstancyLocus_homeomorph_preimage (e : X ≃ₜ Y) (w : Y → ℕ)
    (S : Set Y) :
    localConstancyLocus (w ∘ e) (e ⁻¹' S) = e ⁻¹' localConstancyLocus w S := by
  ext x
  constructor
  · rintro ⟨hxS, U, hU, hxU, hconst⟩
    refine ⟨hxS, e '' U, e.isOpenMap U hU, ?_, ?_⟩
    · exact ⟨x, hxU, rfl⟩
    · intro y hy
      rcases hy.1 with ⟨x', hx'U, hx'y⟩
      have hx'S : x' ∈ e ⁻¹' S := by
        change e x' ∈ S
        rw [hx'y]
        exact hy.2
      have hconst' := hconst x' ⟨hx'U, hx'S⟩
      simpa [Function.comp_def, hx'y] using hconst'
  · rintro ⟨hxS, V, hV, hexV, hconst⟩
    refine ⟨hxS, e ⁻¹' V, hV.preimage e.continuous, hexV, ?_⟩
    intro x' hx'
    exact hconst (e x') ⟨hx'.1, hx'.2⟩

-- @node: helper:weight-derivative-homeomorphism
/-- For a homeomorphism e and a natural-number weight w on its target,
[the derivative at every ordinal stage of the weight transported along e is the inverse image
of the derivative of w at that stage](goal). -/
lemma weightDerivative_homeomorph_preimage (e : X ≃ₜ Y) (w : Y → ℕ)
    (α : Ordinal.{u}) :
    weightDerivative (w ∘ e) α = e ⁻¹' weightDerivative w α := by
  unfold weightDerivative
  induction α using Ordinal.limitRecOn with
  | zero => simp only [OrdinalApprox.gfpApprox_zero, preimage_univ]
  | add_one β ih =>
      rw [OrdinalApprox.gfpApprox_add_one _ (subset_univ _) β,
        OrdinalApprox.gfpApprox_add_one _ (subset_univ _) β, ih]
      change _ \ localConstancyLocus (w ∘ e) _ = e ⁻¹' (_ \ _)
      rw [localConstancyLocus_homeomorph_preimage, preimage_sdiff]
  | limit β hβ ih =>
      rw [OrdinalApprox.gfpApprox_of_isSuccLimit (weightRemoval (w ∘ e)) hβ,
        OrdinalApprox.gfpApprox_of_isSuccLimit (weightRemoval w) hβ]
      simp only [iInf_eq_iInter, preimage_iInter]
      exact iInter_congr fun i => ih i.1 i.2

-- @node: helper:weight-stratum-homeomorphism
/-- For a homeomorphism e and a natural-number weight w on its target,
[the stratum at every ordinal stage of the transported weight is the inverse image of the
corresponding stratum of w](goal). -/
lemma weightStratum_homeomorph_preimage (e : X ≃ₜ Y) (w : Y → ℕ)
    (α : Ordinal.{u}) :
    weightStratum (w ∘ e) α = e ⁻¹' weightStratum w α := by
  unfold weightStratum
  rw [weightDerivative_homeomorph_preimage e w α,
    weightDerivative_homeomorph_preimage e w (α + 1), preimage_sdiff]

-- @node: helper:point-order-homeomorphism
/-- For a homeomorphism e, a natural-number weight w on its target, and a point x in its source,
[the point order of x for the transported weight equals the point order of its image for w](goal).
-/
lemma pointOrder_homeomorph (e : X ≃ₜ Y) (w : Y → ℕ) (x : X) :
    pointOrder (w ∘ e) x = pointOrder w (e x) := by
  unfold pointOrder
  congr 1
  ext α
  change x ∈ weightStratum (w ∘ e) α ↔ e x ∈ weightStratum w α
  rw [weightStratum_homeomorph_preimage]
  simp

-- @node: helper:point-rank-homeomorphism
/-- For a homeomorphism e, a natural-number weight w on its target, and a point x in its source,
[the point rank of x for the transported weight equals the point rank of its image for w](goal).
-/
lemma pointRank_homeomorph (e : X ≃ₜ Y) (w : Y → ℕ) (x : X) :
    pointRank (w ∘ e) x = pointRank w (e x) := by
  simp [pointRank, pointOrder_homeomorph]

-- @node: helper:space-rank-homeomorphism
/-- For a homeomorphism e and a natural-number weight w on its target,
[the space rank of the weight transported along e equals the space rank of w](goal). -/
lemma spaceRank_homeomorph (e : X ≃ₜ Y) (w : Y → ℕ) :
    spaceRank (w ∘ e) = spaceRank w := by
  unfold spaceRank
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro x
    calc
      pointRank (w ∘ e) x = pointRank w (e x) := pointRank_homeomorph e w x
      _ ≤ ⨆ y, pointRank w y := Ordinal.le_iSup (fun y => pointRank w y) (e x)
  · apply Ordinal.iSup_le
    intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    calc
      pointRank w (e x) = pointRank (w ∘ e) x := (pointRank_homeomorph e w x).symm
      _ ≤ ⨆ x, pointRank (w ∘ e) x :=
        Ordinal.le_iSup (fun x => pointRank (w ∘ e) x) x

end Papers.PedersenFellMooreRanks
