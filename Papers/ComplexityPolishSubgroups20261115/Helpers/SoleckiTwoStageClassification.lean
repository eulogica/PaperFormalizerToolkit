module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiSuccessorExactClassification
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiLimitExactClassification
public import Papers.ComplexityPolishSubgroups20261115.Helpers.NonarchActionClassificationCosets
public import Papers.ComplexityPolishSubgroups20261115.Literature.CountableStructurePublishedInputs
public import Papers.ComplexityPolishSubgroups20261115.TLemmaDeltaComplexity2

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set BorelHierarchy FractionalOrdinal CosetComplexity Topology TopologicalSpace Order
open scoped Ordinal

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]

theorem stage_terminal_sigma_three_iff_ambient (H : PolishSubgroup G) (a : CountableOrdinal) :
    sourceInStageSigma H a 3 ↔ IsSigma G (1 + a.val + 2) (H.subgroup : Set G) := by
  let S := soleckiStage H a
  let _ : TopologicalSpace S.subgroup := S.topology
  let _ : PseudoMetricSpace G := pseudoMetrizableSpacePseudoMetric _
  let two := CountableOrdinal.one.succ
  have hTwo : two.val = 2 := one_add_one_eq_two
  have hOneTwo : (1 : Ordinal.{0}) + 2 = 3 := by norm_num
  constructor
  · intro h
    obtain ⟨A, hA, hEq⟩ := (unrelativize H a two).1
      (soleckiSourceSlice H a : Set S.subgroup)
      (by simpa only [hTwo, hOneTwo] using h)
    have hImage := soleckiSourceSlice_image H a
    rw [← hEq, image_preimage_eq_inter_range] at hImage
    have hRange : Set.range (S.subgroup.subtype : S.subgroup → G) = (S.subgroup : Set G) := by
      ext x
      exact ⟨by rintro ⟨y, rfl⟩; exact y.property, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
    rw [hRange] at hImage
    rw [← hImage]
    have hStage := (theorem_characterize_solecki H a).2.1.2
    have hPos : 0 < (1 + a.val + 1 : Ordinal.{0}) := zero_lt_one.trans_le
      ((show (1 : Ordinal.{0}) ≤ 1 + a.val from le_self_add).trans le_self_add)
    have hA' : IsSigma G (1 + a.val + 2) A := by simpa only [hTwo] using hA
    have hS : IsSigma G (1 + a.val + 2) (S.subgroup : Set G) := by
      simpa only [add_assoc, one_add_one_eq_two] using hStage.to_sigma_succ hPos
    exact IsSigma.inter_of_pos (zero_lt_one.trans_le
      ((show (1 : Ordinal.{0}) ≤ 1 + a.val from le_self_add).trans le_self_add)) hA' hS
  · intro h
    have hTrace := (corollary_relativize H a two H.subgroup le_rfl H.borel_carrier).1
      (by simpa only [hTwo] using h)
    simpa only [hTwo, hOneTwo, sourceInStageSigma, soleckiSourceSlice, Subgroup.coe_comap] using hTrace

/-- When the relative difference condition fails, the actual ambient class is
the exact higher multiplicative class. -/
theorem soleckiSuccessor_exact_pi_of_not_relative_difference (H : PolishSubgroup G)
    (a : CountableOrdinal) (hRank : soleckiRank H = a.val + 1)
    (hNot : ¬ sourceInStageDifferencePi H a 2) :
    cosetBorelIndex H = whole a.succ ∧ IsPi G (1 + a.val + 2) (H.subgroup : Set G) ∧
      ¬ IsSigma G (1 + a.val + 2) (H.subgroup : Set G) := by
  let _ : PseudoMetricSpace G := pseudoMetrizableSpacePseudoMetric _
  let _ : MeasurableSpace G := borel G
  let _ : BorelSpace G := ⟨rfl⟩
  have hStage := soleckiStage_at_exact_rank H a.succ hRank
  have hRawPi := (theorem_characterize_solecki H a.succ).2.1.2
  rw [hStage, CountableOrdinal.succ_val] at hRawPi
  have hPi : IsPi G (1 + a.val + 2) (H.subgroup : Set G) := by
    simpa only [add_assoc, one_add_one_eq_two] using hRawPi
  have hNotSigma : ¬ IsSigma G (1 + a.val + 2) (H.subgroup : Set G) := by
    intro hSigma
    have hDiff := difference_at_successor_of_delta_at_next H a ⟨hSigma, hPi⟩
    have hRel := (corollary_relativize H a CountableOrdinal.one H.subgroup le_rfl H.borel_carrier).2.2 hDiff
    apply hNot
    simpa only [CountableOrdinal.one, one_add_one_eq_two, sourceInStageDifferencePi,
      soleckiSourceSlice, Subgroup.coe_comap] using hRel
  have hWhole : wholeRank a.succ = 1 + a.val + 2 := by
    rw [wholeRank, if_pos ⟨a.val, rfl⟩, successorRank, CountableOrdinal.succ_val]
    simp only [add_assoc, one_add_one_eq_two]
  refine ⟨borelIndex_eq_whole_of_exact_pi H.borel_carrier a.succ ?_ ?_, hPi, hNotSigma⟩
  · rwa [hWhole]
  · rwa [hWhole]

/-- For a successor predecessor, the earlier relative additive test gives
the exact ambient additive class when it holds. -/
theorem soleckiSuccessor_exact_additive_of_two_stage_test (H : PolishSubgroup G)
    (a : CountableOrdinal) (hRank : soleckiRank H = a.succ.val + 1)
    (hEarlier : sourceInStageSigma H a 3) :
    cosetBorelIndex H = nextLower a ∧
      IsSigma G (1 + a.val + 2) (H.subgroup : Set G) ∧
      ¬ IsPi G (1 + a.val + 2) (H.subgroup : Set G) := by
  let _ : PseudoMetricSpace G := pseudoMetrizableSpacePseudoMetric _
  let _ : MeasurableSpace G := borel G
  let _ : BorelSpace G := ⟨rfl⟩
  have hA := (stage_terminal_sigma_three_iff_ambient H a).1 hEarlier
  have hP := not_isPi_ambient_of_stage_ne H a.succ (soleckiPredecessor_ne_source H a.succ hRank)
  have hDegree : successorRank a.succ.val = 1 + a.val + 2 := by
    rw [successorRank, CountableOrdinal.succ_val]
    simp only [add_assoc, one_add_one_eq_two]
  change ¬ IsPi G (successorRank a.succ.val) (H.subgroup : Set G) at hP
  rw [hDegree] at hP
  refine ⟨(borelIndex_eq_lower_iff_exact_successor_sigma H.borel_carrier a.succ ⟨a.val, rfl⟩).mpr
    ?_, hA, hP⟩
  simpa only [hDegree] using And.intro hA hP

/-- When the relative Sigma2 condition holds at a successor predecessor but
the earlier additive test fails, the least index is the half step. -/
theorem soleckiSuccessor_exact_difference_of_failed_two_stage_test (H : PolishSubgroup G)
    (a : CountableOrdinal) (hRank : soleckiRank H = a.succ.val + 1)
    (hSmall : sourceInStageSigma H a.succ 2) (hEarlier : ¬ sourceInStageSigma H a 3) :
    cosetBorelIndex H = half a.succ ∧
      IsDifferencePi G (successorRank a.succ.val) (H.subgroup : Set G) ∧
      ¬ IsDifferencePi G (successorRank a.succ.val) (H.subgroup : Set G)ᶜ := by
  let S := soleckiStage H a.succ
  let _ : TopologicalSpace S.subgroup := S.topology
  let _ : PseudoMetricSpace G := pseudoMetrizableSpacePseudoMetric _
  let _ : MeasurableSpace G := borel G
  let _ : BorelSpace G := ⟨rfl⟩
  have hStageDiff : sourceInStageDifferencePi H a.succ 2 :=
    hSmall.toDifferencePi (show (0 : Ordinal.{0}) < 2 by norm_num)
  have hRaw := (unrelativize_subgroup H a.succ (soleckiSourceSlice H a.succ)).2.1 hStageDiff
  rw [soleckiSourceSlice_image H a.succ] at hRaw
  have hP := not_isPi_ambient_of_stage_ne H a.succ (soleckiPredecessor_ne_source H a.succ hRank)
  have hNotSigma : ¬ IsSigma G (successorRank a.succ.val) (H.subgroup : Set G) := by
    intro h
    apply hEarlier
    apply (stage_terminal_sigma_three_iff_ambient H a).2
    simpa only [successorRank, CountableOrdinal.succ_val, add_assoc, one_add_one_eq_two] using h
  have hNotDual : ¬ IsDifferencePi G (successorRank a.succ.val) (H.subgroup : Set G)ᶜ := by
    intro hDual
    let r := (CountableOrdinal.one.add a.succ).succ
    have hr : 1 ≤ r.val := (show 1 ≤ 1 + a.succ.val from le_self_add).trans (lt_add_one _).le
    exact (H.dualDifference_collapse r hr hDual).elim hP hNotSigma
  exact ⟨borelIndex_eq_half_of_exact_successor_difference H.borel_carrier _ ⟨a.val, rfl⟩
    hRaw hNotDual, hRaw, hNotDual⟩

theorem nonarchimedean_sourceInStageSigma_two_of_three (H : PolishSubgroup G)
    (hNA : @NonarchimedeanGroup H.subgroup _ H.topology) (a : CountableOrdinal)
    (h : sourceInStageSigma H a 3) : sourceInStageSigma H a 2 := by
  let S := soleckiStage H a
  have hHS : H.subgroup ≤ S.subgroup := soleckiStage_contains H a
  have hRange : ((PolishSubgroup.inclusion hHS).range : Set S.subgroup) =
      (soleckiSourceSlice H a : Set S.subgroup) := Set.ext (mem_inclusion_range_iff hHS)
  have hClass := countableStructuresClassifiability_of_nonarchimedean_subgroup H hNA
  have hSmall := (relativeCountableStructureCollapse hHS hClass (hRange ▸ h)).1
  rwa [hRange] at hSmall

theorem nonarchimedean_sourceInStage_difference_implies_sigma_two (H : PolishSubgroup G)
    (hNA : @NonarchimedeanGroup H.subgroup _ H.topology) (a : CountableOrdinal)
    (h : sourceInStageDifferencePi H a 2) : sourceInStageSigma H a 2 := by
  let S := soleckiStage H a
  let _ : TopologicalSpace S.subgroup := S.topology
  let _ : PolishSpace S.subgroup := S.polish
  let _ : PseudoMetricSpace S.subgroup := pseudoMetrizableSpacePseudoMetric _
  apply nonarchimedean_sourceInStageSigma_two_of_three H hNA a
  simpa only [show (2 : Ordinal.{0}) + 1 = 3 by norm_num] using
    h.to_sigma_succ (show (0 : Ordinal.{0}) < 2 by norm_num)

theorem nonarchimedean_not_two_stage_test_at_exact_rank (H : PolishSubgroup G)
    (hNA : @NonarchimedeanGroup H.subgroup _ H.topology) (a : CountableOrdinal)
    (hRank : soleckiRank H = a.succ.val + 1) : ¬ sourceInStageSigma H a 3 := by
  intro h
  have hs := nonarchimedean_sourceInStageSigma_two_of_three H hNA a h
  let S := soleckiStage H a
  let _ : TopologicalSpace S.subgroup := S.topology
  apply soleckiPredecessor_ne_source H a.succ hRank
  apply soleckiStage_succ_eq_of_relative_isPi_three H a
  change @IsPi S.subgroup S.topology 3 (S.subgroup.subtype ⁻¹' (H.subgroup : Set G))
  simpa only [show (2 : Ordinal.{0}) + 1 = 3 by norm_num,
    soleckiSourceSlice, Subgroup.coe_comap] using
    hs.to_pi_succ (show (0 : Ordinal.{0}) < 2 by norm_num)

end Papers.ComplexityPolishSubgroups20261115
