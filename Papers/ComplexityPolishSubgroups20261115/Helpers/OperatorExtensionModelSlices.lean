module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.OperatorExtensionTraceTransport
public import Papers.ComplexityPolishSubgroups20261115.TRangeInverseAdjointCriterion

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Topology TopologicalSpace BorelHierarchy CanonicalModels BidualImages
open scoped Ordinal

universe u

attribute [local instance] CanonicalModels.instDualAdd CanonicalModels.instDualNorm
  CanonicalModels.instDoubleDualAdd CanonicalModels.instDoubleDualNorm

section BanachPresentation

variable {E N B Y : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [AddCommGroup N] [Module ℝ N] [TopologicalSpace N] [ContinuousSMul ℝ N]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B] [SeparableSpace (StrongBidual B)]
  [AddCommGroup Y] [Module ℝ Y] [UniformSpace Y] [BanachTree.FrechetSpace Y] [SeparableSpace Y]

/-- A compatible Banach presentation with separable bidual transfers the bounded-image
lemma back to the precise trace in the original model. -/
theorem isPi_bidualBallTrace_image_of_banachPresentation
    (r : E →L[ℝ] N) (v : N →L[ℝ] Y) (hv : Function.Injective v)
    (g : N ≃L[ℝ] B) (η : CountableOrdinal) (hη : 1 ≤ η.val)
    (hRange : IsPi Y (1 + η.val + 1) (range v)) (b : ℝ) :
    IsPi Y (1 + η.val) (v '' bidualBallTrace r b) := by
  let vB := v.comp g.symm.toContinuousLinearMap
  let rB := g.toContinuousLinearMap.comp r
  have hRangeEq : range vB = range v := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨g.symm z, rfl⟩
    · rintro ⟨x, rfl⟩
      refine ⟨g x, ?_⟩
      change v (g.symm (g x)) = v x
      rw [g.symm_apply_apply]
  have hTraceEq : vB '' bidualBallTrace rB b = v '' bidualBallTrace r b := by
    dsimp only [rB]
    rw [← image_bidualBallTrace_continuousLinearEquiv, Set.image_image]
    have hComp : (vB : B → Y) ∘ g = v := by
      funext x
      change v (g.symm (g x)) = v x
      rw [g.symm_apply_apply]
    change (((vB : B → Y) ∘ g) '' bidualBallTrace r b) = v '' bidualBallTrace r b
    rw [hComp]
  rw [← hTraceEq]
  exact add_lem_bounded_images vB (hv.comp g.symm.injective) η hη (hRangeEq.symm ▸ hRange)
    (isClosed_bidualBallTrace rB b) (isBounded_bidualBallTrace rB b)

end BanachPresentation

section LimitModel

variable {E N Y : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [AddCommGroup N] [Module ℝ N] [TopologicalSpace N] [IsTopologicalAddGroup N] [PolishSpace N]
  [ContinuousSMul ℝ N]
  [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y] [PolishSpace Y]

/-- At a positive limit the sharper range criterion and closedness of the original
trace give the required bound in the original ambient space. -/
theorem isPi_bidualBallTrace_image_of_limit
    (r : E →L[ℝ] N) (v : N →L[ℝ] Y) (hv : Function.Injective v)
    (η : CountableOrdinal) (hη : Order.IsSuccLimit η.val)
    (hInv : InverseBorelClassLE (modelRangeInverse (v : N → Y)) η) (b : ℝ) :
    IsPi Y (1 + η.val) (v '' bidualBallTrace r b) := by
  have hCase := operator_range_inverse_criterion v hv η
  have hRange := hCase.2 (Or.inr hη) (hCase.1.mpr hInv)
  exact isPi_image_of_closed_inverse_and_range hv η hInv hRange (isClosed_bidualBallTrace r b)

end LimitModel

end Papers.ComplexityPolishSubgroups20261115
