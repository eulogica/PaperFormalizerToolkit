module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachFixedTargetTransfer
public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachC0Target

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115.BanachRealizations

open Set Topology TopologicalSpace FractionalOrdinal CompactTargetTransfer
open scoped ZeroAtInfty

/-- The Banach domain and actual compact injection of a realization. -/
structure CompactRangeOperator (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] where
  Domain : Type
  [instNormedAddCommGroup : NormedAddCommGroup Domain]
  [instNormedSpace : NormedSpace ℝ Domain]
  [instCompleteSpace : CompleteSpace Domain]
  [instSeparableSpace : SeparableSpace Domain]
  operator : Domain →L[ℝ] Y
  injective : Function.Injective operator
  compact : IsCompactOperator operator

attribute [local instance] CompactRangeOperator.instNormedAddCommGroup
  CompactRangeOperator.instNormedSpace CompactRangeOperator.instCompleteSpace
  CompactRangeOperator.instSeparableSpace

/-- The actual operator range as a Borel set with the required least index. -/
def CompactRangeOperator.HasIndex {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (W : CompactRangeOperator Y) (ξ : FractionalOrdinal) : Prop :=
  letI : MeasurableSpace Y := borel Y
  letI : BorelSpace Y := ⟨rfl⟩
  ∃ hBorel : MeasurableSet (range W.operator), borelIndex Y (range W.operator) hBorel = ξ

/-- A compact realization in some separable Banach target, with proper range. -/
structure CompactRealization (ξ : FractionalOrdinal) where
  Target : Type
  [instNormedAddCommGroup : NormedAddCommGroup Target]
  [instNormedSpace : NormedSpace ℝ Target]
  [instCompleteSpace : CompleteSpace Target]
  [instSeparableSpace : SeparableSpace Target]
  witness : CompactRangeOperator Target
  proper : range witness.operator ≠ univ
  index : witness.HasIndex ξ

attribute [local instance] CompactRealization.instNormedAddCommGroup
  CompactRealization.instNormedSpace CompactRealization.instCompleteSpace
  CompactRealization.instSeparableSpace

theorem CompactRangeOperator.proper_of_positive_index {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {ξ : FractionalOrdinal}
    (W : CompactRangeOperator Y) (hIndex : W.HasIndex ξ) (hPos : whole CountableOrdinal.zero < ξ) :
    range W.operator ≠ univ := by
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  obtain ⟨hB, hI⟩ := hIndex
  exact fun h ↦ nonclosed_of_positive_borelIndex hB (hI ▸ hPos) (h ▸ isClosed_univ)

theorem exists_fixedTarget_of_compactRealization {ξ : FractionalOrdinal}
    (W : CompactRealization ξ) (Y : Type*)
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [SeparableSpace Y]
    (hY : ¬ FiniteDimensional ℝ Y) :
    ∃ V : CompactRangeOperator Y, V.HasIndex ξ ∧
      (whole CountableOrdinal.zero < ξ → DenseRange V.operator) := by
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  by_cases hZero : ξ = whole CountableOrdinal.zero
  · subst ξ
    let : Nontrivial Y := not_subsingleton_iff_nontrivial.mp fun h ↦ by
      let : Subsingleton Y := h
      exact hY (FiniteDimensional.of_injective (0 : Y →ₗ[ℝ] ℝ)
        (fun _ _ _ ↦ Subsingleton.elim _ _))
    obtain ⟨y, hy⟩ := exists_ne (0 : Y)
    obtain ⟨hCompact, hInj, hB, hI⟩ := closedIndex_of_toSpanSingleton y hy
    exact ⟨⟨ℝ, ContinuousLinearMap.toSpanSingleton ℝ y, hInj, hCompact⟩, ⟨hB, hI⟩,
      fun h ↦ (lt_irrefl _ h).elim⟩
  · have hPos := lt_of_le_of_ne (whole_zero_le ξ) (fun h ↦ hZero h.symm)
    let : MeasurableSpace W.Target := borel W.Target
    let : BorelSpace W.Target := ⟨rfl⟩
    obtain ⟨hB, hI⟩ := W.index
    have hPos' : whole CountableOrdinal.zero < borelIndex W.Target (range W.witness.operator) hB := by
      rw [hI]
      exact hPos
    obtain ⟨S, hC, hInj, hD, hBS, hIS⟩ :=
      exists_dense_compact_realization_same_index hY W.witness.operator W.witness.injective
        W.witness.compact hB hPos'
    exact ⟨⟨W.witness.Domain, S, hInj, hC⟩, ⟨hBS, hIS.trans hI⟩, fun _ ↦ hD⟩

theorem exists_c0Target_of_compactRealization {ξ : FractionalOrdinal}
    (W : CompactRealization ξ) (Z : Type*)
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    [SeparableSpace Z] [Nontrivial Z] :
    ∃ V : CompactRangeOperator C₀(ℕ, Z), V.HasIndex ξ ∧
      (whole CountableOrdinal.zero < ξ → DenseRange V.operator) := by
  let : CompleteSpace C₀(ℕ, Z) := completeSpace_c0Target
  let : SeparableSpace C₀(ℕ, Z) := separableSpace_c0Target
  exact exists_fixedTarget_of_compactRealization W C₀(ℕ, Z) c0Target_not_finiteDimensional

end Papers.ComplexityPolishSubgroups20261115.BanachRealizations
