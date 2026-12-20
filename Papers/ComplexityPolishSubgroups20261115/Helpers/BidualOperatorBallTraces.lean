module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.BidualCompactImages
public import Papers.ComplexityPolishSubgroups20261115.Helpers.OperatorRanges

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.BidualImages

open Set Topology

section FrechetTarget

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [ContinuousSMul ℝ F]

/-- The trace of the bidual image of a norm ball on the original target, using
its actual evaluation map and the same weak-star codomain for both maps. -/
def bidualBallTrace (r : E →L[ℝ] F) (b : ℝ) : Set F :=
  canonicalWeakStarBidual ⁻¹'
    (StrongDual.toWeakDual '' (strongBidualAdjoint r '' Metric.closedBall 0 b))

theorem isClosed_bidualBallTrace (r : E →L[ℝ] F) (b : ℝ) : IsClosed (bidualBallTrace r b) :=
  (isClosed_weakImage_of_isCompact r (WeakDual.isCompact_closedBall _ _)).preimage
    canonicalWeakStarBidual.continuous

/-- The canonical trace of the whole bidual image is the countable union of
the same traces of increasing norm balls. -/
theorem iUnion_bidualBallTrace_eq (r : E →L[ℝ] F) :
    (⋃ n : ℕ, bidualBallTrace r (n + 1)) = canonicalWeakStarBidual ⁻¹'
      (StrongDual.toWeakDual '' range (strongBidualAdjoint r)) := by
  ext y
  constructor
  · intro hy
    obtain ⟨n, hMem⟩ := mem_iUnion.mp hy
    obtain ⟨_, ⟨z, _, rfl⟩, hEq⟩ := hMem
    exact ⟨strongBidualAdjoint r z, mem_range_self z, hEq⟩
  · rintro ⟨_, ⟨z, rfl⟩, hEq⟩
    obtain ⟨n, hNorm⟩ := exists_nat_gt ‖z‖
    refine mem_iUnion.mpr ⟨n, strongBidualAdjoint r z, ⟨z, ?_, rfl⟩, hEq⟩
    exact Metric.mem_closedBall.mpr ((dist_zero_right z).trans_le
      (hNorm.le.trans (le_add_of_nonneg_right zero_le_one)))

end FrechetTarget

section BanachModel

attribute [local instance] CanonicalModels.instDualAdd CanonicalModels.instDualNorm
  CanonicalModels.instDoubleDualAdd CanonicalModels.instDoubleDualNorm

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- For a normed target the closed weak-star trace is norm bounded in the
original model norm, by the norm of the actual second adjoint. -/
theorem isBounded_bidualBallTrace (r : E →L[ℝ] F) (b : ℝ) :
    Bornology.IsBounded (bidualBallTrace r b) := by
  apply (Metric.isBounded_closedBall (x := (0 : F)) (r := ‖strongBidualAdjoint r‖ * b)).subset
  rintro y ⟨_, ⟨z, hz, rfl⟩, hy⟩
  have hEq : strongBidualAdjoint r z = NormedSpace.inclusionInDoubleDual ℝ F y := by
    apply StrongDual.toWeakDual.injective
    apply DFunLike.ext
    intro φ
    exact congrArg (fun w : WeakStarBidual F ↦ w φ) hy
  have hNorm : ‖z‖ ≤ b := by
    exact (dist_zero_right z).symm.trans_le (Metric.mem_closedBall.mp hz)
  rw [Metric.mem_closedBall, dist_zero_right]
  calc
    ‖y‖ = ‖NormedSpace.inclusionInDoubleDual ℝ F y‖ :=
      (NormedSpace.inclusionInDoubleDualLi (E := F) ℝ).norm_map y |>.symm
    _ = ‖strongBidualAdjoint r z‖ := congrArg norm hEq.symm
    _ ≤ ‖strongBidualAdjoint r‖ * ‖z‖ := (strongBidualAdjoint r).le_opNorm z
    _ ≤ ‖strongBidualAdjoint r‖ * b := mul_le_mul_of_nonneg_left hNorm (norm_nonneg _)

end BanachModel

end Papers.ComplexityPolishSubgroups20261115.BidualImages
