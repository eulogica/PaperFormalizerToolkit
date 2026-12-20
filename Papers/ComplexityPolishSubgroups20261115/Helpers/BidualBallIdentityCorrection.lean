module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.BidualCompactImages
public import Papers.ComplexityPolishSubgroups20261115.Helpers.OperatorRanges

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.BidualImages

open Set Function CanonicalModels
open scoped Pointwise

/-- If the set removed from `D` is the full fiber saturation of `range j`, then
every surviving image avoids `T '' (j '' C)`. A fiber meeting `D` and containing
`j x` with `x ∉ C` witnesses the reverse inclusion's failure. -/
theorem image_sdiff_range_saturation_subset_and_witness {X Y Z : Type*}
    (j : X → Y) (T : Y → Z) (C : Set X) (D S : Set Y)
    (hSat : S = T ⁻¹' (T '' range j)) (hInj : Injective (T ∘ j)) :
    T '' (D \ S) ⊆ T '' D \ T '' (j '' C) ∧
    ∀ x ∉ C, ∀ z ∈ D, T z = T (j x) →
      T (j x) ∈ (T '' D \ T '' (j '' C)) \ T '' (D \ S) := by
  rw [hSat, image_sdiff_preimage]
  have hSmall : T '' (j '' C) ⊆ T '' range j := image_mono (image_subset_range j C)
  refine ⟨fun _ hy ↦ ⟨hy.1, fun h ↦ hy.2 (hSmall h)⟩, ?_⟩
  intro x hx z hz hEq
  refine ⟨⟨⟨z, hz, hEq⟩, ?_⟩, ?_⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, hyx⟩
    have h : y = x := hInj hyx
    exact hx (h ▸ hy)
  · intro hy
    exact hy.2 ⟨j x, mem_range_self x, rfl⟩

/-- Every omitted image has a fiber meeting both `D` and the image of a point outside `C`. -/
theorem exists_fiber_witness_of_mem_image_sdiff_range_saturation {X Y Z : Type*}
    (j : X → Y) (T : Y → Z) (C : Set X) (D S : Set Y)
    (hSat : S = T ⁻¹' (T '' range j)) {y : Z}
    (hy : y ∈ (T '' D \ T '' (j '' C)) \ T '' (D \ S)) :
    ∃ x ∉ C, ∃ z ∈ D, T z = T (j x) := by
  rw [hSat, image_sdiff_preimage] at hy
  have hRange : y ∈ T '' range j := by
    by_contra h
    exact hy.2 ⟨hy.1.1, h⟩
  obtain ⟨_, ⟨x, rfl⟩, hJ⟩ := hRange
  obtain ⟨z, hz, hTz⟩ := hy.1.1
  exact ⟨x, fun hx ↦ hy.1.2 ⟨j x, ⟨x, hx, rfl⟩, hJ⟩, z, hz, hTz.trans hJ.symm⟩

attribute [local instance] CanonicalModels.instDualAdd CanonicalModels.instDualNorm
  CanonicalModels.instDoubleDualAdd CanonicalModels.instDoubleDualNorm

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [SeparatingDual ℝ F]

private theorem bidual_canonical_image_injective (R : E →L[ℝ] F) (hR : Injective R) :
    Injective (strongBidualAdjoint R ∘ NormedSpace.inclusionInDoubleDual ℝ E) := by
  intro x y hxy
  let j := NormedSpace.inclusionInDoubleDual ℝ E
  let T := strongBidualAdjoint R
  change T (j x) = T (j y) at hxy
  have h0 : T (j (x - y)) = 0 := by rw [map_sub, map_sub, hxy, sub_self]
  apply sub_eq_zero.mp
  apply hR
  rw [map_zero]
  exact (strongBidualAdjoint_canonical_eq_zero_iff R (x - y)).mp h0

/-- The right side of Claim D always lies in the left side. A point outside the original
unit ball with a representative in the bidual unit ball makes this inclusion strict. -/
theorem unitBall_image_sdiff_of_full_saturation (R : E →L[ℝ] F) (hR : Injective R) :
    let j := NormedSpace.inclusionInDoubleDual ℝ E
    let T := strongBidualAdjoint R
    let K := (T.ker : Set (StrongBidual E))
    let D := Metric.closedBall (0 : StrongBidual E) 1
    let C := Metric.closedBall (0 : E) 1
    T '' (D \ (range j + K)) ⊆ T '' D \ T '' (j '' C) ∧
    ∀ x : E, 1 < ‖x‖ → ∀ k ∈ K, ‖j x + k‖ ≤ 1 →
      T (j x) ∈ (T '' D \ T '' (j '' C)) \ T '' (D \ (range j + K)) := by
  let j := NormedSpace.inclusionInDoubleDual ℝ E
  let T := strongBidualAdjoint R
  let K := (T.ker : Set (StrongBidual E))
  let C := Metric.closedBall (0 : E) 1
  let D := Metric.closedBall (0 : StrongBidual E) 1
  have hSat : range j + K = T ⁻¹' (T '' range j) := strongBidualAdjoint_saturation R (range j)
  obtain ⟨hSubset, hWitness⟩ :=
    image_sdiff_range_saturation_subset_and_witness j T C D (range j + K)
      hSat (bidual_canonical_image_injective R hR)
  refine ⟨hSubset, ?_⟩
  intro x hx k hk hBall
  have hxC : x ∉ C := by
    intro h
    have hxNorm : ‖x‖ ≤ 1 := by simpa only [C, Metric.mem_closedBall, dist_zero_right] using h
    exact (not_lt_of_ge hxNorm) hx
  have hD : j x + k ∈ D := by
    change dist (j x + k) 0 ≤ 1
    rwa [dist_zero_right]
  have hkZero : T k = 0 := hk
  have hSame : T (j x + k) = T (j x) := by rw [map_add, hkZero, add_zero]
  exact hWitness x hxC (j x + k) hD hSame

/-- The reverse inclusion in Claim D fails exactly when projection along the kernel
sends a point of the bidual unit ball in `range j + K` outside the original unit ball. -/
theorem unitBall_image_sdiff_of_full_saturation_reverse_fails_iff
    (R : E →L[ℝ] F) (hR : Injective R) :
    let j := NormedSpace.inclusionInDoubleDual ℝ E
    let T := strongBidualAdjoint R
    let K := (T.ker : Set (StrongBidual E))
    let D := Metric.closedBall (0 : StrongBidual E) 1
    let C := Metric.closedBall (0 : E) 1
    (¬ T '' D \ T '' (j '' C) ⊆ T '' (D \ (range j + K))) ↔
      ∃ x : E, 1 < ‖x‖ ∧ ∃ k ∈ K, ‖j x + k‖ ≤ 1 := by
  let j := NormedSpace.inclusionInDoubleDual ℝ E
  let T := strongBidualAdjoint R
  let K := (T.ker : Set (StrongBidual E))
  let C := Metric.closedBall (0 : E) 1
  let D := Metric.closedBall (0 : StrongBidual E) 1
  have hSat : range j + K = T ⁻¹' (T '' range j) := strongBidualAdjoint_saturation R (range j)
  constructor
  · intro h
    obtain ⟨y, hy, hy'⟩ := not_subset.mp h
    obtain ⟨x, hx, z, hz, hTz⟩ :=
      exists_fiber_witness_of_mem_image_sdiff_range_saturation j T C D (range j + K) hSat
        ⟨hy, hy'⟩
    have hzSat : z ∈ range j + K := by
      rw [hSat]
      exact ⟨j x, mem_range_self x, hTz.symm⟩
    obtain ⟨_, ⟨u, rfl⟩, k, hk, hSum⟩ := hzSat
    have hkZero : T k = 0 := hk
    have hu : u = x := bidual_canonical_image_injective R hR (show T (j u) = T (j x) by
      rwa [← hSum, map_add, hkZero, add_zero] at hTz)
    subst u
    have hxNorm : 1 < ‖x‖ := by
      apply lt_of_not_ge
      intro hNorm
      exact hx (by simpa only [C, Metric.mem_closedBall, dist_zero_right] using hNorm)
    have hBall : ‖j x + k‖ ≤ 1 := by
      change j x + k = z at hSum
      change dist z (0 : StrongBidual E) ≤ 1 at hz
      rwa [← dist_zero_right, hSum]
    exact ⟨x, hxNorm, k, hk, hBall⟩
  · rintro ⟨x, hx, k, hk, hBall⟩ h
    obtain ⟨hMem, hNot⟩ := (unitBall_image_sdiff_of_full_saturation R hR).2 x hx k hk hBall
    exact hNot (h hMem)

end Papers.ComplexityPolishSubgroups20261115.BidualImages
