module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.BidualCompactMaps
public import Papers.ComplexityPolishSubgroups20261115.Helpers.OperatorRanges
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.LocallyConvex.WeakDual
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Normed.Operator.NNNorm

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.BidualImages

open Set Function Topology

attribute [local instance] CanonicalModels.instDualAdd CanonicalModels.instDualNorm
  CanonicalModels.instDoubleDualAdd CanonicalModels.instDoubleDualNorm

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

set_option maxHeartbeats 800000 in
/-- The unit-ball inclusion in Goldstine's theorem, obtained by weak-star separation. -/
theorem weakStar_mem_closure_canonical_unitBall (z : StrongBidual E) (hz : ‖z‖ ≤ 1) :
    StrongDual.toWeakDual z ∈ closure ((canonicalWeakStarBidual (F := E)) '' Metric.ball 0 1) := by
  let j := canonicalWeakStarBidual (F := E)
  let C := closure (j '' Metric.ball (0 : E) 1)
  have hC : Convex ℝ C := ((convex_ball (0 : E) 1).linear_image j.toLinearMap).closure
  let : LocallyConvexSpace ℝ (WeakStarBidual E) := by
    change LocallyConvexSpace ℝ (WeakBilin (topDualPairing ℝ (StrongDual ℝ E)))
    exact WeakBilin.locallyConvexSpace
  change StrongDual.toWeakDual z ∈ C
  by_contra hzC
  obtain ⟨f, a, hf, haz⟩ := geometric_hahn_banach_closed_point hC isClosed_closure hzC
  obtain ⟨ψ, hψ⟩ := LinearMap.dualEmbedding_surjective (topDualPairing ℝ (StrongDual ℝ E)) f
  have hEval (w : WeakStarBidual E) : f w = w ψ := by
    rw [← hψ]
    rfl
  have hBelow (x : E) (hx : ‖x‖ < 1) : ψ x < a := by
    have h := hf (j x) (subset_closure ⟨x, mem_ball_zero_iff.mpr hx, rfl⟩)
    rw [hEval] at h
    exact h
  have hNorm : ‖ψ‖ ≤ a := by
    by_contra! hLarge
    obtain ⟨x, hx, hLargeX⟩ := ψ.exists_lt_apply_of_lt_opNorm hLarge
    have hPos := hBelow x hx
    have hNeg := hBelow (-x) (by simpa only [norm_neg] using hx)
    rw [map_neg] at hNeg
    have hAbs : ‖ψ x‖ < a := by
      rw [Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith, hPos⟩
    exact (not_lt_of_ge hAbs.le) hLargeX
  have hBound : z ψ ≤ a := calc
    z ψ ≤ ‖z ψ‖ := Real.le_norm_self _
    _ ≤ ‖z‖ * ‖ψ‖ := z.le_opNorm ψ
    _ ≤ ‖ψ‖ := mul_le_of_le_one_left (norm_nonneg _) hz
    _ ≤ a := hNorm
  rw [hEval] at haz
  exact (not_lt_of_ge hBound) haz

/-- The canonical weak-star evaluation is the weak version of the norm-isometric one. -/
theorem canonicalWeakStarBidual_eq_toWeakDoubleDual (y : Y) :
    canonicalWeakStarBidual y = StrongDual.toWeakDual (NormedSpace.inclusionInDoubleDual ℝ Y y) := by
  apply DFunLike.ext
  intro ψ
  rfl

set_option maxHeartbeats 800000 in
/-- The unit ball of the actual bidual is sent into the canonical copy of the norm-compact
closure of the original open unit ball's image. -/
theorem strongBidualAdjoint_unitBall_mem_canonical_compactImage (T : E →L[ℝ] Y)
    (hT : IsCompactOperator T) (z : StrongBidual E) (hz : ‖z‖ ≤ 1) :
    ∃ y ∈ closure (T '' Metric.ball (0 : E) 1),
      NormedSpace.inclusionInDoubleDual ℝ Y y = strongBidualAdjoint T z := by
  let K := closure (T '' Metric.ball (0 : E) 1)
  let j := canonicalWeakStarBidual (F := E)
  let i := canonicalWeakStarBidual (F := Y)
  let W := weakStarBidualAdjoint T
  have hK : IsCompact K :=
    (isCompactOperator_iff_isCompact_closure_image_ball T.toLinearMap zero_lt_one).mp hT
  have hClosed : IsClosed (W ⁻¹' (i '' K)) :=
    (hK.image i.continuous).isClosed.preimage (continuous_weakStarBidualAdjoint T)
  have hSub : j '' Metric.ball (0 : E) 1 ⊆ W ⁻¹' (i '' K) := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨T x, subset_closure ⟨x, hx, rfl⟩, ?_⟩
    apply DFunLike.ext
    intro ψ
    rfl
  have hMem := closure_minimal hSub hClosed (weakStar_mem_closure_canonical_unitBall z hz)
  obtain ⟨y, hy, hEq⟩ := hMem
  refine ⟨y, hy, StrongDual.toWeakDual.injective ?_⟩
  simpa only [i, W, canonicalWeakStarBidual_eq_toWeakDoubleDual, weakStarBidualAdjoint,
    StrongDual.toStrongDual_toWeakDual] using hEq

set_option maxHeartbeats 800000 in
/-- Every value of the second adjoint of a compact operator has a canonical representative. -/
theorem strongBidualAdjoint_mem_canonicalRange (T : E →L[ℝ] Y) (hT : IsCompactOperator T)
    (z : StrongBidual E) : strongBidualAdjoint T z ∈ (NormedSpace.inclusionInDoubleDual ℝ Y).range := by
  let r := max ‖z‖ 1
  have hr : 0 < r := zero_lt_one.trans_le (le_max_right _ _)
  have hScale : ‖r⁻¹ • z‖ ≤ 1 := calc
    ‖r⁻¹ • z‖ = r⁻¹ * ‖z‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hr.le)]
    _ ≤ r⁻¹ * r := mul_le_mul_of_nonneg_left (le_max_left _ _) (inv_nonneg.mpr hr.le)
    _ = 1 := inv_mul_cancel₀ hr.ne'
  obtain ⟨y, _, hy⟩ := strongBidualAdjoint_unitBall_mem_canonical_compactImage T hT (r⁻¹ • z) hScale
  refine ⟨r • y, ?_⟩
  change NormedSpace.inclusionInDoubleDual ℝ Y (r • y) = strongBidualAdjoint T z
  rw [map_smul, hy, map_smul, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]

set_option maxHeartbeats 1000000 in
/-- The literal second adjoint of a compact operator factors through the canonical target.
The resulting compact operator restricts along canonical evaluation to the original map. -/
theorem exists_compact_strongBidualFactor (T : E →L[ℝ] Y) (hT : IsCompactOperator T) :
    ∃ U : StrongBidual E →L[ℝ] Y,
      IsCompactOperator U ∧
      (NormedSpace.inclusionInDoubleDual ℝ Y).comp U = strongBidualAdjoint T ∧
      U.comp (NormedSpace.inclusionInDoubleDual ℝ E) = T := by
  let j := NormedSpace.inclusionInDoubleDual ℝ Y
  let J := NormedSpace.inclusionInDoubleDualLi (E := Y) ℝ
  let e := J.equivRange
  let S := (strongBidualAdjoint T).codRestrict j.range (strongBidualAdjoint_mem_canonicalRange T hT)
  let U : StrongBidual E →L[ℝ] Y := e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp S
  have hEval (z : StrongBidual E) : j (U z) = strongBidualAdjoint T z :=
    congrArg Subtype.val (e.apply_symm_apply (S z))
  refine ⟨U, ?_, ContinuousLinearMap.ext hEval, ?_⟩
  · apply (isCompactOperator_iff_image_closedBall_subset_compact U.toLinearMap zero_lt_one).mpr
    have hCompact := (isCompactOperator_iff_isCompact_closure_image_ball T.toLinearMap zero_lt_one).mp hT
    refine ⟨closure (T '' Metric.ball (0 : E) 1), hCompact, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨y, hy, hEq⟩ := strongBidualAdjoint_unitBall_mem_canonical_compactImage T hT z
      (mem_closedBall_zero_iff.mp hz)
    have hUy : U z = y := J.injective ((hEval z).trans hEq.symm)
    change U z ∈ closure (T '' Metric.ball (0 : E) 1)
    rwa [hUy]
  · apply ContinuousLinearMap.ext
    intro x
    change U (NormedSpace.inclusionInDoubleDual ℝ E x) = T x
    apply J.injective
    change j (U (NormedSpace.inclusionInDoubleDual ℝ E x)) = j (T x)
    rw [hEval]
    apply DFunLike.ext
    intro ψ
    rfl

end Papers.ComplexityPolishSubgroups20261115.BidualImages
