module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SequenceNonarchAmbientPointclasses
public import Papers.ComplexityPolishSubgroups20261115.Literature.CountableStructurePublishedInputs
public import Papers.ComplexityPolishSubgroups20261115.Foundations.DifferenceLemma

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set Topology Order BorelHierarchy CountableStructures
open scoped Ordinal

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]

/-- A first-column type predecessor has exact ambient difference class at a
successor stage, assuming classifiability of the actual ambient coset relation. -/
theorem exactDifference_ambient_of_relative_sigmaTwo_succ
    (N : PolishSubgroup G) (d : CountableOrdinal)
    (hClass : @CountableStructuresClassifiability G (borel G)
      (fun x y ↦ (x, y) ∈ CosetComplexity.relation N.subgroup))
    (hSi : let S := soleckiStage N d.succ
      @IsSigma S.subgroup S.topology 2 (soleckiSourceSlice N d.succ : Set S.subgroup))
    (hNe : soleckiStage N d.succ ≠ N) :
    IsDifferencePi G (1 + d.succ.val + 1) (N.subgroup : Set G) ∧
      ¬ IsDifferencePi G (1 + d.succ.val + 1) (N.subgroup : Set G)ᶜ := by
  have hP : ¬ IsPi G (1 + d.succ.val + 1) (N.subgroup : Set G) :=
    not_isPi_ambient_of_stage_ne N d.succ hNe
  have hS : ¬ IsSigma G (1 + d.succ.val + 1) (N.subgroup : Set G) := by
    let K := soleckiStage N d
    let _ : TopologicalSpace K.subgroup := K.topology
    let two := CountableOrdinal.succ CountableOrdinal.one
    have hTwo : two.val = 2 := by simp [two, CountableOrdinal.one, one_add_one_eq_two]
    have hRank : 1 + d.succ.val + 1 = 1 + d.val + two.val := by
      change 1 + (d.val + 1) + 1 = 1 + d.val + two.val
      rw [hTwo]
      simp only [add_assoc, one_add_one_eq_two]
    intro h
    rw [hRank] at h
    have hNK : N.subgroup ≤ K.subgroup := soleckiStage_contains N d
    have hThree := (corollary_relativize N d two N.subgroup le_rfl N.borel_carrier).1 h
    have hEq : ((PolishSubgroup.inclusion hNK).range : Set K.subgroup) =
        K.subgroup.subtype ⁻¹' (N.subgroup : Set G) :=
      Set.ext (CosetComplexity.mem_inclusion_range_iff hNK)
    have hThree' : @IsSigma K.subgroup K.topology 3 ((PolishSubgroup.inclusion hNK).range : Set K.subgroup) := by
      rw [hEq]
      simpa only [hTwo, show (1 : Ordinal.{0}) + 2 = 3 by norm_num] using hThree
    have hTwo' := (CosetComplexity.relativeCountableStructureCollapse hNK hClass hThree').1
    rw [hEq] at hTwo'
    apply hNe
    apply soleckiStage_succ_eq_of_relative_isPi_three N d
    change @IsPi K.subgroup K.topology 3 (K.subgroup.subtype ⁻¹' (N.subgroup : Set G))
    simpa only [show (2 : Ordinal.{0}) + 1 = 3 by norm_num] using
      hTwo'.to_pi_succ (show (0 : Ordinal.{0}) < 2 by norm_num)
  constructor
  · let _ : TopologicalSpace (soleckiStage N d.succ).subgroup := (soleckiStage N d.succ).topology
    have hD := (unrelativize_subgroup N d.succ (soleckiSourceSlice N d.succ)).2.1
      (hSi.toDifferencePi (show (0 : Ordinal.{0}) < 2 by norm_num))
    rwa [soleckiSourceSlice_image N d.succ] at hD
  · intro hDual
    let a : CountableOrdinal := (CountableOrdinal.one.add d.succ).succ
    have hPos : 1 ≤ a.val := le_self_add.trans (lt_add_one _).le
    exact (N.dualDifference_collapse a hPos hDual).elim hP hS

end Papers.ComplexityPolishSubgroups20261115
