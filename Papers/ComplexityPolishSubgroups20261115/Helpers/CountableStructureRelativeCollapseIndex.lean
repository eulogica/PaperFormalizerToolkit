module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.CosetOrbitAction
public import Papers.ComplexityPolishSubgroups20261115.Foundations.BorelIndexCharacterization
public import Papers.ComplexityPolishSubgroups20261115.Helpers.Pointclasses

@[expose] public section
namespace Papers.ComplexityPolishSubgroups20261115.CosetComplexity

open BorelHierarchy FractionalOrdinal
open scoped Ordinal

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]

/-- As a subset of the intermediate intrinsic group, the carrier is precisely
the preimage of the original subgroup under the inclusion into the ambient group. -/
theorem measurableSet_intrinsicSubgroupRange {N K : PolishSubgroup G}
    (hNK : N.subgroup ≤ K.subgroup) :
    @MeasurableSet K.subgroup (@borel K.subgroup K.topology)
      ((PolishSubgroup.inclusion hNK).range : Set K.subgroup) := by
  have hCarrier : ((PolishSubgroup.inclusion hNK).range : Set K.subgroup) =
      (fun x : K.subgroup ↦ (x : G)) ⁻¹' (N.subgroup : Set G) :=
    Set.ext (mem_inclusion_range_iff hNK)
  rw [hCarrier]
  exact N.borel_carrier.preimage K.measurable_inclusion

/-- The least fractional index of the actual subgroup carrier in the
intermediate group's intrinsic topology. -/
noncomputable def intrinsicCosetBorelIndex {N K : PolishSubgroup G}
    (hNK : N.subgroup ≤ K.subgroup) : FractionalOrdinal :=
  let _ : TopologicalSpace K.subgroup := K.topology
  let _ : MeasurableSpace K.subgroup := borel _
  let _ : BorelSpace K.subgroup := ⟨rfl⟩
  borelIndex K.subgroup ((PolishSubgroup.inclusion hNK).range : Set K.subgroup)
    (measurableSet_intrinsicSubgroupRange hNK)

/-- The index bound in the manuscript's relative collapse is exactly
the second additive pointclass condition in the intrinsic topology. -/
theorem intrinsicCosetBorelIndex_le_half_iff {N K : PolishSubgroup G}
    (hNK : N.subgroup ≤ K.subgroup) :
    intrinsicCosetBorelIndex hNK ≤ half CountableOrdinal.zero ↔
      @IsSigma K.subgroup K.topology 2 ((PolishSubgroup.inclusion hNK).range : Set K.subgroup) := by
  let _ : TopologicalSpace K.subgroup := K.topology
  let _ : PolishSpace K.subgroup := K.polish
  let _ : MeasurableSpace K.subgroup := borel _
  let _ : BorelSpace K.subgroup := ⟨rfl⟩
  let A : Set K.subgroup := (PolishSubgroup.inclusion hNK).range
  let a := CountableOrdinal.zero
  have ha : ¬ ∃ β : Ordinal.{0}, a.val = β + 1 := by
    rintro ⟨β, hβ⟩
    exact (ne_of_gt (add_pos_of_right (zero_lt_one' Ordinal) β)) hβ.symm
  have hTwo : (1 : Ordinal.{0}) + a.val + 1 = 2 := by
    change (1 : Ordinal.{0}) + 0 + 1 = 2
    rw [add_zero, one_add_one_eq_two]
  have hClass := cumulative_half_of_not_successor K.subgroup a ha A
  rw [hTwo] at hClass
  exact (borelIndex_le_iff_cumulative_polish A (measurableSet_intrinsicSubgroupRange hNK)
    (half a)).trans hClass

end Papers.ComplexityPolishSubgroups20261115.CosetComplexity
