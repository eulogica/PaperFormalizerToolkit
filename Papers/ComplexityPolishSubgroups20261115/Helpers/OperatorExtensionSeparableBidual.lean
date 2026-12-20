module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.OperatorLemmas
public import Papers.ComplexityPolishSubgroups20261115.Helpers.BidualCompactMaps

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.BidualSeparability

open Function Set TopologicalSpace BidualImages

attribute [local instance] CanonicalModels.instDualAdd CanonicalModels.instDualNorm
  CanonicalModels.instDoubleDualAdd CanonicalModels.instDoubleDualNorm

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The actual normed quotient's pullback on strong duals is isometric. The
reverse norm inequality uses representatives arbitrarily close to the quotient norm. -/
noncomputable def quotientDualPullbackIsometry (K : Submodule ℝ X) [IsClosed (K : Set X)] :
    StrongDual ℝ (X ⧸ K) →ₗᵢ[ℝ] StrongDual ℝ X where
  toLinearMap := (pullback K.mkQL).toLinearMap
  norm_map' g := by
    apply le_antisymm
    · apply (pullback K.mkQL g).opNorm_le_bound (norm_nonneg g)
      intro x
      change ‖g (K.mkQL x)‖ ≤ ‖g‖ * ‖x‖
      exact (g.le_opNorm (K.mkQL x)).trans
        (mul_le_mul_of_nonneg_left (Submodule.Quotient.norm_mk_le K x) (norm_nonneg g))
    · let f := pullback K.mkQL g
      change ‖g‖ ≤ ‖f‖
      apply g.opNorm_le_bound (norm_nonneg f)
      intro y
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hd : 0 < 1 + ‖f‖ := by positivity
      obtain ⟨x, hx, hxn⟩ := Submodule.Quotient.norm_mk_lt y (div_pos hε hd)
      change K.mkQL x = y at hx
      have hfx := f.le_opNorm x
      change ‖g (K.mkQL x)‖ ≤ ‖f‖ * ‖x‖ at hfx
      rw [hx] at hfx
      have hδ : ‖f‖ * (ε / (1 + ‖f‖)) ≤ ε := by
        rw [← mul_div_assoc, div_le_iff₀ hd]
        nlinarith
      calc
        ‖g y‖ ≤ ‖f‖ * ‖x‖ := hfx
        _ ≤ ‖f‖ * (‖y‖ + ε / (1 + ‖f‖)) :=
          mul_le_mul_of_nonneg_left hxn.le (norm_nonneg f)
        _ ≤ ‖f‖ * ‖y‖ + ε := by rw [mul_add]; exact add_le_add le_rfl hδ

/-- Restriction to the dual image of the quotient map is surjective by norm-preserving
Hahn–Banach extension. Hence the quotient inherits the ambient bidual's separability. -/
theorem separable_bidual_quotient_of_closed [SeparableSpace (StrongBidual X)]
    (K : Submodule ℝ X) [IsClosed (K : Set X)] : SeparableSpace (StrongBidual (X ⧸ K)) := by
  let q := quotientDualPullbackIsometry K
  let f := q.toContinuousLinearMap
  have hf : ∀ x, ‖x‖ ≤ (1 : ℝ) * ‖f x‖ := by
    intro x
    change ‖x‖ ≤ (1 : ℝ) * ‖q x‖
    rw [one_mul, q.norm_map]
  have hs : Surjective (pullback (X := StrongDual ℝ (X ⧸ K)) (Y := StrongDual ℝ X) f) := by
    intro g
    obtain ⟨z, hz, _⟩ := pullback_preimage_of_bound f zero_le_one hf g
    exact ⟨z, hz⟩
  exact hs.denseRange.separableSpace
    (pullback (X := StrongDual ℝ (X ⧸ K)) (Y := StrongDual ℝ X) f).continuous

/-- The actual normed subspace inherits separability of its bidual through the isometric
second adjoint of the inclusion, using norm-preserving Hahn–Banach restriction. -/
theorem separable_bidual_submodule [SeparableSpace (StrongBidual X)]
    (Z : Submodule ℝ X) : SeparableSpace (StrongBidual Z) :=
  subspace_bidual_separable Z.subtypeₗᵢ

/-- The actual quotient `Z ⧸ K` occurring in the extension construction has separable
strong bidual when the original real normed space has separable fourth dual. -/
theorem extensionQuotient_separable_bidual [SeparableSpace (StrongBidual (StrongBidual X))]
    (Z : Submodule ℝ (StrongBidual X)) (K : Submodule ℝ Z) [IsClosed (K : Set Z)] :
    SeparableSpace (StrongBidual (Z ⧸ K)) := by
  have : SeparableSpace (StrongBidual Z) := separable_bidual_submodule Z
  exact separable_bidual_quotient_of_closed K

end Papers.ComplexityPolishSubgroups20261115.BidualSeparability
