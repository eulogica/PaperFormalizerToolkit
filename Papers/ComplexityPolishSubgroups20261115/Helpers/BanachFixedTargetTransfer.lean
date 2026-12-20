module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.CompactRangeClosedTarget
public import Papers.ComplexityPolishSubgroups20261115.Helpers.CompactDenseBiorthogonalOperator
public import Papers.ComplexityPolishSubgroups20261115.Helpers.Pointclasses
public import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.CompactTargetTransfer

open Set Topology TopologicalSpace BorelHierarchy FractionalOrdinal CompactDenseEmbedding
open scoped Ordinal

theorem whole_zero_le (ξ : FractionalOrdinal) : whole CountableOrdinal.zero ≤ ξ := by
  apply le_of_not_gt
  rintro h
  rcases FractionalOrdinal.lt_iff.mp h with hBase | ⟨_, hTag⟩
  · change (base ξ).val < 0 at hBase
    exact (not_lt_of_ge (show (0 : Ordinal.{0}) ≤ (base ξ).val from zero_le)) hBase
  · change (tag ξ).val < 0 at hTag
    exact (Nat.not_lt_zero _) hTag

private theorem cumulative_whole_zero_iff_closed {X : Type*} [TopologicalSpace X] (A : Set X) :
    Cumulative X (whole CountableOrdinal.zero) A ↔ IsClosed A := by
  have hZero : ¬∃ b : Ordinal.{0}, CountableOrdinal.zero.val = b + 1 := by
    rintro ⟨b, hb⟩
    exact (ne_of_gt (zero_le.trans_lt (lt_add_one b))) hb.symm
  simpa only [CountableOrdinal.zero, add_zero, isPi_one_iff] using
    cumulative_whole_of_not_successor X CountableOrdinal.zero hZero A

theorem borelIndex_eq_whole_zero_of_closed {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {A : Set X} (hA : MeasurableSet A) (hClosed : IsClosed A) :
    borelIndex X A hA = whole CountableOrdinal.zero :=
  le_antisymm (borelIndex_le_of_cumulative _ _ hA
    ((cumulative_whole_zero_iff_closed A).mpr hClosed)) (whole_zero_le _)

theorem nonclosed_of_positive_borelIndex {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {A : Set X} (hA : MeasurableSet A)
    (hPos : whole CountableOrdinal.zero < borelIndex X A hA) : ¬ IsClosed A :=
  fun h ↦ (ne_of_gt hPos) (borelIndex_eq_whole_zero_of_closed hA h)

section Fixed

variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [SeparableSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [SeparableSpace Y]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

/-- Any existing compact realization of positive index can be transferred to
the prescribed Banach space, densely and with the same source space. -/
theorem exists_dense_compact_realization_same_index
    (hY : ¬ FiniteDimensional ℝ Y) (T : E →L[ℝ] X) (hInj : Function.Injective T)
    (hCompact : IsCompactOperator T) (hBorel : MeasurableSet (range T))
    (hPos : whole CountableOrdinal.zero < borelIndex X (range T) hBorel) :
    ∃ S : E →L[ℝ] Y, IsCompactOperator S ∧ Function.Injective S ∧ DenseRange S ∧
      ∃ hImage : MeasurableSet (range S),
        borelIndex Y (range S) hImage = borelIndex X (range T) hBorel := by
  have hNC := nonclosed_of_positive_borelIndex hBorel hPos
  let Z := closedRangeTarget T
  let : CompleteSpace Z := (isClosed_closedRangeTarget T).completeSpace_coe
  let : SeparableSpace Z := inferInstanceAs (SeparableSpace (closedRangeTarget T))
  let : MeasurableSpace Z := borel Z
  let : BorelSpace Z := ⟨rfl⟩
  obtain ⟨P, hP, hPI, hPD⟩ :=
    exists_compact_injective_denseRange (infiniteDimensional_closedRangeTarget T hNC) hY
  let R := rangeRestriction T
  have hRD : DenseRange R := denseRange_rangeRestriction T
  have hRC : IsCompactOperator R := isCompactOperator_rangeRestriction T hCompact
  have hRI : Function.Injective R := injective_rangeRestriction T hInj
  obtain ⟨hBR, hIndex⟩ := borelIndex_rangeRestriction T hBorel
  obtain ⟨hBP, hTargetIndex⟩ :=
    borelIndex_comp_of_compactOperator R hRC P hPI (nonclosed_rangeRestriction T hNC) hBR
  exact ⟨P.comp R, hRC.clm_comp P, hPI.comp hRI, hPD.comp hRD P.continuous,
    hBP, hTargetIndex.trans hIndex⟩

end Fixed

section Closed

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y] [BorelSpace Y]

/-- A line in the target realizes the closed class by a compact injection. -/
theorem closedIndex_of_toSpanSingleton (y : Y) (hy : y ≠ 0) :
    let T := ContinuousLinearMap.toSpanSingleton ℝ y
    IsCompactOperator T ∧ Function.Injective T ∧
      ∃ hBorel : MeasurableSet (range T), borelIndex Y (range T) hBorel = whole CountableOrdinal.zero := by
  let T := ContinuousLinearMap.toSpanSingleton ℝ y
  have hClosed : IsClosed (range T) := T.toLinearMap.range.closed_of_finiteDimensional
  have hBorel := hClosed.measurableSet
  refine ⟨isCompactOperator_of_locallyCompactSpace_rng T, ?_, hBorel,
    borelIndex_eq_whole_zero_of_closed hBorel hClosed⟩
  intro a b hab
  have hZero : (a - b) • y = 0 := by
    rw [sub_smul]
    exact sub_eq_zero.mpr hab
  exact sub_eq_zero.mp ((smul_eq_zero.mp hZero).resolve_right hy)

end Closed

end Papers.ComplexityPolishSubgroups20261115.CompactTargetTransfer
