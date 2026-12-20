module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.CompactCarrierFractionalTransfer
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.CompactTargetTransfer

open Set Topology TopologicalSpace BorelHierarchy FractionalOrdinal
open scoped Ordinal

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] (T : E →L[ℝ] X)

/-- The fixed-target proof first replaces the ambient space by the closed
linear span of the actual range. -/
def closedRangeTarget : Submodule ℝ X := T.toLinearMap.range.topologicalClosure

theorem isClosed_closedRangeTarget : IsClosed (closedRangeTarget T : Set X) :=
  Submodule.isClosed_topologicalClosure _

theorem mem_closedRangeTarget (x : E) : T x ∈ closedRangeTarget T :=
  Submodule.le_topologicalClosure _ ⟨x, rfl⟩

def rangeRestriction : E →L[ℝ] closedRangeTarget T :=
  T.codRestrict _ (mem_closedRangeTarget T)

theorem rangeRestriction_range_image :
    Subtype.val '' range (rangeRestriction T) = range T := by
  rw [← range_comp]
  rfl

theorem denseRange_rangeRestriction : DenseRange (rangeRestriction T) := by
  intro y
  rw [(isClosed_closedRangeTarget T).isClosedEmbedding_subtypeVal.isEmbedding.closure_eq_preimage_closure_image]
  change (y : X) ∈ closure ((Subtype.val : closedRangeTarget T → X) '' range (rangeRestriction T))
  rw [rangeRestriction_range_image]
  exact y.property

theorem injective_rangeRestriction (hT : Function.Injective T) : Function.Injective (rangeRestriction T) :=
  fun _ _ h ↦ hT (congrArg Subtype.val h)

theorem isCompactOperator_rangeRestriction (hT : IsCompactOperator T) :
    IsCompactOperator (rangeRestriction T) :=
  hT.codRestrict (mem_closedRangeTarget T) (isClosed_closedRangeTarget T)

theorem nonclosed_rangeRestriction (hT : ¬ IsClosed (range T)) :
    ¬ IsClosed (range (rangeRestriction T)) := by
  intro h
  apply hT
  rw [← rangeRestriction_range_image]
  exact (isClosed_closedRangeTarget T).isClosedEmbedding_subtypeVal.isClosedMap _ h

theorem infiniteDimensional_closedRangeTarget (hT : ¬ IsClosed (range T)) :
    ¬ FiniteDimensional ℝ (closedRangeTarget T) := by
  intro hFinite
  let : FiniteDimensional ℝ (closedRangeTarget T) := hFinite
  have hLe : T.toLinearMap.range ≤ closedRangeTarget T := Submodule.le_topologicalClosure _
  let i := Submodule.inclusion hLe
  have hi : Function.Injective i := fun _ _ h ↦
    Subtype.ext (congrArg (fun z : closedRangeTarget T ↦ (z : X)) h)
  let : FiniteDimensional ℝ T.toLinearMap.range := FiniteDimensional.of_injective i hi
  exact hT T.toLinearMap.range.closed_of_finiteDimensional

theorem borelIndex_rangeRestriction [MeasurableSpace X] [BorelSpace X]
    (hT : MeasurableSet (range T)) :
    letI : MeasurableSpace (closedRangeTarget T) := borel (closedRangeTarget T)
    letI : BorelSpace (closedRangeTarget T) := ⟨rfl⟩
    ∃ hRestricted : MeasurableSet (range (rangeRestriction T)),
      borelIndex (closedRangeTarget T) (range (rangeRestriction T)) hRestricted =
        borelIndex X (range T) hT := by
  let : MeasurableSpace (closedRangeTarget T) := borel (closedRangeTarget T)
  let : BorelSpace (closedRangeTarget T) := ⟨rfl⟩
  have hPre : (Subtype.val : closedRangeTarget T → X) ⁻¹' range T = range (rangeRestriction T) := by
    rw [← rangeRestriction_range_image]
    exact Subtype.val_injective.preimage_image _
  have hRestricted : MeasurableSet (range (rangeRestriction T)) :=
    hPre ▸ hT.preimage continuous_subtype_val.measurable
  have hC ξ := cumulative_image_of_isClosedEmbedding
    (A := range (rangeRestriction T)) (isClosed_closedRangeTarget T).isClosedEmbedding_subtypeVal ξ
  refine ⟨hRestricted, le_antisymm ?_ ?_⟩
  · apply borelIndex_le_of_cumulative
    apply (hC _).mp
    rw [rangeRestriction_range_image]
    exact cumulative_borelIndex _ _ hT
  · apply borelIndex_le_of_cumulative
    have h := (hC _).mpr (cumulative_borelIndex _ _ hRestricted)
    rwa [rangeRestriction_range_image] at h

end Papers.ComplexityPolishSubgroups20261115.CompactTargetTransfer
