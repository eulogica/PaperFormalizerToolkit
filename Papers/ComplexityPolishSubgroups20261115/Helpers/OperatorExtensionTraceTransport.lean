module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.BidualOperatorBallTraces

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.BidualImages

open Set

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [ContinuousSMul ℝ F]
  [AddCommGroup G] [Module ℝ G] [TopologicalSpace G] [ContinuousSMul ℝ G]

theorem mem_bidualBallTrace_iff (r : E →L[ℝ] F) (b : ℝ) (y : F) :
    y ∈ bidualBallTrace r b ↔ ∃ z ∈ Metric.closedBall (0 : StrongBidual E) b,
      ∀ φ : StrongDual ℝ F, z (φ.comp r) = φ y := by
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, hy⟩
    exact ⟨z, hz, fun φ ↦ congrArg (fun w : WeakStarBidual F ↦ w φ) hy⟩
  · rintro ⟨z, hz, hZ⟩
    refine ⟨strongBidualAdjoint r z, ⟨z, hz, rfl⟩, ?_⟩
    exact DFunLike.ext _ _ hZ

/-- Compatible Banach presentations transport the precise canonical trace of the
bidual ball image. Both descriptions use the same vector in the source bidual. -/
theorem image_bidualBallTrace_continuousLinearEquiv (r : E →L[ℝ] F)
    (g : F ≃L[ℝ] G) (b : ℝ) :
    g '' bidualBallTrace r b = bidualBallTrace (g.toContinuousLinearMap.comp r) b := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨z, hz, hZ⟩ := (mem_bidualBallTrace_iff r b x).mp hx
    apply (mem_bidualBallTrace_iff _ b _).mpr
    refine ⟨z, hz, fun φ ↦ ?_⟩
    have h := hZ (φ.comp g.toContinuousLinearMap)
    rw [ContinuousLinearMap.comp_assoc] at h
    exact h
  · intro hY
    obtain ⟨z, hz, hZ⟩ := (mem_bidualBallTrace_iff _ b y).mp hY
    refine ⟨g.symm y, (mem_bidualBallTrace_iff r b (g.symm y)).mpr ⟨z, hz, ?_⟩, g.apply_symm_apply y⟩
    intro φ
    have h := hZ (φ.comp g.symm.toContinuousLinearMap)
    have hComp : (φ.comp g.symm.toContinuousLinearMap).comp (g.toContinuousLinearMap.comp r) = φ.comp r := by
      ext x
      change φ (g.symm (g (r x))) = φ (r x)
      rw [g.symm_apply_apply]
    rwa [hComp] at h

end Papers.ComplexityPolishSubgroups20261115.BidualImages
