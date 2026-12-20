module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.CountableStructureRealizationBaseCarriers
public import Papers.ComplexityPolishSubgroups20261115.Helpers.Pointclasses
public import Papers.ComplexityPolishSubgroups20261115.TTheoremPolishableComplexity

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115.CountableStructures.Realization

open Set CosetComplexity BorelHierarchy FractionalOrdinal
open scoped Ordinal

private theorem zero_not_successor :
    ¬ ∃ β : Ordinal.{0}, CountableOrdinal.zero.val = β + 1 := by
  rintro ⟨β, hβ⟩
  exact (ne_of_gt (add_pos_of_right (zero_lt_one' Ordinal) β)) hβ.symm

private theorem whole_zero_le (ξ : FractionalOrdinal) : whole CountableOrdinal.zero ≤ ξ := by
  apply le_of_not_gt
  intro h
  rcases lt_iff.mp h with hBase | ⟨_, hTag⟩
  · change (base ξ).val < 0 at hBase
    exact (not_lt_of_ge (show (0 : Ordinal.{0}) ≤ (base ξ).val from zero_le)) hBase
  · change (tag ξ).val < 0 at hTag
    exact (Nat.not_lt_zero _) hTag

private theorem eq_whole_zero_of_lt_half_zero {ξ : FractionalOrdinal}
    (h : ξ < half CountableOrdinal.zero) : ξ = whole CountableOrdinal.zero := by
  rcases lt_iff.mp h with hBase | ⟨hBase, hTag⟩
  · change (base ξ).val < 0 at hBase
    exact (not_lt_of_ge (show (0 : Ordinal.{0}) ≤ (base ξ).val from zero_le) hBase).elim
  · change base ξ = CountableOrdinal.zero at hBase
    have hNotOne : tag ξ ≠ 1 := by
      intro ht
      have hSucc : ∃ β : Ordinal.{0}, (base ξ).val = β + 1 := ξ.property ht
      rw [hBase] at hSucc
      exact zero_not_successor hSucc
    have hk : (tag ξ).val < 2 := hTag
    have hNe : (tag ξ).val ≠ 1 := fun e ↦ hNotOne (Fin.ext e)
    have hZero : (tag ξ).val = 0 := by omega
    exact (eq_whole_of_tag_zero (Fin.ext hZero)).trans (congrArg whole hBase)

private theorem cumulative_whole_zero_iff_closed {X : Type*} [TopologicalSpace X] (A : Set X) :
    Cumulative X (whole CountableOrdinal.zero) A ↔ IsClosed A := by
  have h := cumulative_whole_of_not_successor X CountableOrdinal.zero zero_not_successor A
  change Cumulative X (whole CountableOrdinal.zero) A ↔ IsPi X (1 + 0) A at h
  rw [add_zero] at h
  exact h.trans (isPi_one_iff X)

private theorem cumulative_half_zero_iff_sigma_two {X : Type*} [TopologicalSpace X] (A : Set X) :
    Cumulative X (half CountableOrdinal.zero) A ↔ IsSigma X 2 A := by
  have h := cumulative_half_of_not_successor X CountableOrdinal.zero zero_not_successor A
  change Cumulative X (half CountableOrdinal.zero) A ↔ IsSigma X (1 + 0 + 1) A at h
  simpa only [add_zero, one_add_one_eq_two] using h

private theorem borelIndex_eq_whole_zero_of_closed {X : Type*}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (A : Set X) (hA : MeasurableSet A) (hClosed : IsClosed A) :
    borelIndex X A hA = whole CountableOrdinal.zero := by
  apply le_antisymm _ (whole_zero_le _)
  exact (borelIndex_le_iff_cumulative_polish A hA _).mpr
    ((cumulative_whole_zero_iff_closed A).mpr hClosed)

private theorem borelIndex_eq_half_zero_of_sigma_two_nonclosed {X : Type*}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (A : Set X) (hA : MeasurableSet A) (hSigma : IsSigma X 2 A) (hNotClosed : ¬ IsClosed A) :
    borelIndex X A hA = half CountableOrdinal.zero := by
  apply le_antisymm
  · exact (borelIndex_le_iff_cumulative_polish A hA _).mpr
      ((cumulative_half_zero_iff_sigma_two A).mpr hSigma)
  · apply le_of_not_gt
    intro h
    have hZero := eq_whole_zero_of_lt_half_zero h
    have hC := cumulative_borelIndex X A hA
    rw [hZero] at hC
    exact hNotClosed ((cumulative_whole_zero_iff_closed A).mp hC)

theorem cosetBorelIndex_trivialIntPolishSubgroup :
    cosetBorelIndex trivialIntPolishSubgroup = whole CountableOrdinal.zero := by
  let _ : MeasurableSpace IntPower := borel _
  let _ : BorelSpace IntPower := ⟨rfl⟩
  apply borelIndex_eq_whole_zero_of_closed _ trivialIntPolishSubgroup.borel_carrier
  change IsClosed ((⊥ : Subgroup IntPower) : Set IntPower)
  simpa only [Subgroup.coe_bot] using isClosed_singleton (x := (1 : IntPower))

theorem cosetBorelIndex_finiteSupportIntPolishSubgroup :
    cosetBorelIndex finiteSupportIntPolishSubgroup = half CountableOrdinal.zero := by
  let _ : MeasurableSpace IntPower := borel _
  let _ : BorelSpace IntPower := ⟨rfl⟩
  exact borelIndex_eq_half_zero_of_sigma_two_nonclosed _ finiteSupportIntPolishSubgroup.borel_carrier
    isSigma_two_finiteSupportSubgroup not_isClosed_finiteSupportSubgroup

theorem not_isPi_two_finiteSupportSubgroup :
    ¬ IsPi IntPower 2 (finiteSupportSubgroup : Set IntPower) := by
  intro h
  exact not_isClosed_finiteSupportSubgroup
    (isClosed_subgroup_of_isGδ finiteSupportSubgroup (CosetComplexity.isGδ_of_isPi_two h))

/-- The two base realizations in the actual integer power. Both witnesses are
nonopen, are intrinsically non-Archimedean, and have classifiable coset relations. -/
theorem exists_nonarchimedean_intPower_subgroup_at_base_index (ξ : FractionalOrdinal)
    (hξ : ξ = whole CountableOrdinal.zero ∨ ξ = half CountableOrdinal.zero) :
    ∃ N : PolishSubgroup IntPower,
      ¬ IsOpen (N.subgroup : Set IntPower) ∧
        @NonarchimedeanGroup N.subgroup _ N.topology ∧ cosetBorelIndex N = ξ ∧
        @CountableStructuresClassifiability IntPower (borel _)
          (fun x y ↦ (x, y) ∈ relation N.subgroup) := by
  rcases hξ with rfl | rfl
  · have hN : @NonarchimedeanGroup trivialIntPolishSubgroup.subgroup _
        trivialIntPolishSubgroup.topology := by
      unfold trivialIntPolishSubgroup
      exact discretePolishSubgroup_nonarchimedean _ _
    exact ⟨trivialIntPolishSubgroup, not_isOpen_bot_intPower, hN,
      cosetBorelIndex_trivialIntPolishSubgroup,
      countableStructuresClassifiability_of_nonarchimedean_subgroup _ hN⟩
  · have hN : @NonarchimedeanGroup finiteSupportIntPolishSubgroup.subgroup _
        finiteSupportIntPolishSubgroup.topology := by
      unfold finiteSupportIntPolishSubgroup
      exact discretePolishSubgroup_nonarchimedean _ _
    exact ⟨finiteSupportIntPolishSubgroup, not_isOpen_finiteSupportSubgroup, hN,
      cosetBorelIndex_finiteSupportIntPolishSubgroup,
      countableStructuresClassifiability_of_nonarchimedean_subgroup _ hN⟩

end Papers.ComplexityPolishSubgroups20261115.CountableStructures.Realization
