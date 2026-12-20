module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiExactAmbientPointclass
public import Papers.ComplexityPolishSubgroups20261115.Helpers.SoleckiRelativeStabilization
public import Papers.ComplexityPolishSubgroups20261115.Helpers.ExactLowerFractionalIndex
public import Papers.ComplexityPolishSubgroups20261115.Helpers.ExactUpperFractionalIndex
public import Papers.ComplexityPolishSubgroups20261115.Foundations.DifferenceLemma
public import Papers.ComplexityPolishSubgroups20261115.TTheoremPolishableComplexity

@[expose] public section

namespace Papers.ComplexityPolishSubgroups20261115

open Set BorelHierarchy FractionalOrdinal CosetComplexity Topology TopologicalSpace Order
open scoped Ordinal

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]

/-- Additive membership of the actual source trace in the intrinsic stage. -/
abbrev sourceInStageSigma (H : PolishSubgroup G) (a : CountableOrdinal) (i : Ordinal.{0}) :
    Prop :=
  let S := soleckiStage H a
  @IsSigma S.subgroup S.topology i (soleckiSourceSlice H a : Set S.subgroup)

/-- Difference membership of the actual source trace in the intrinsic stage. -/
abbrev sourceInStageDifferencePi (H : PolishSubgroup G) (a : CountableOrdinal) (i : Ordinal.{0}) :
    Prop :=
  let S := soleckiStage H a
  @IsDifferencePi S.subgroup S.topology i (soleckiSourceSlice H a : Set S.subgroup)

theorem soleckiPredecessor_ne_source (H : PolishSubgroup G) (a : CountableOrdinal)
    (hRank : soleckiRank H = a.val + 1) : soleckiStage H a ≠ H := by
  intro hEq
  have hLe := soleckiRank_le_of_stage_eq H a hEq
  rw [hRank] at hLe
  exact (not_le_of_gt (lt_add_one a.val)) hLe

theorem sourceInStageSigma_two_of_ambient (H : PolishSubgroup G) (a : CountableOrdinal)
    (h : IsSigma G (successorRank a.val) (H.subgroup : Set G)) :
    sourceInStageSigma H a 2 := by
  have hTrace := (corollary_relativize H a CountableOrdinal.one H.subgroup le_rfl H.borel_carrier).1 h
  simpa only [CountableOrdinal.one, one_add_one_eq_two, sourceInStageSigma,
    soleckiSourceSlice, Subgroup.coe_comap] using hTrace

/-- Exact relative difference in the predecessor stage gives the exact
ambient difference row at that cut, with its dual excluded. -/
theorem soleckiSuccessor_difference_of_relative_difference (H : PolishSubgroup G)
    (a : CountableOrdinal) (hRank : soleckiRank H = a.val + 1)
    (hDiff : sourceInStageDifferencePi H a 2) (hNotSigma : ¬ sourceInStageSigma H a 2) :
    IsDifferencePi G (successorRank a.val) (H.subgroup : Set G) ∧
      ¬ IsDifferencePi G (successorRank a.val) (H.subgroup : Set G)ᶜ := by
  have hNotPi := not_isPi_ambient_of_stage_ne H a (soleckiPredecessor_ne_source H a hRank)
  have hNotAmbientSigma : ¬ IsSigma G (successorRank a.val) (H.subgroup : Set G) :=
    fun h ↦ hNotSigma (sourceInStageSigma_two_of_ambient H a h)
  constructor
  · have h := (unrelativize_subgroup H a (soleckiSourceSlice H a)).2.1 hDiff
    rwa [soleckiSourceSlice_image H a] at h
  · intro hDual
    let r := (CountableOrdinal.one.add a).succ
    have hr : 1 ≤ r.val := (show 1 ≤ 1 + a.val from le_self_add).trans (lt_add_one _).le
    exact (H.dualDifference_collapse r hr hDual).elim hNotPi hNotAmbientSigma

/-- The corresponding least index for each of the two kinds of predecessor. -/
theorem soleckiSuccessor_index_of_relative_difference (H : PolishSubgroup G)
    (a : CountableOrdinal) (hRank : soleckiRank H = a.val + 1)
    (hDiff : sourceInStageDifferencePi H a 2) (hNotSigma : ¬ sourceInStageSigma H a 2) :
    ((∃ b : Ordinal.{0}, a.val = b + 1) → cosetBorelIndex H = half a) ∧
      ((¬ ∃ b : Ordinal.{0}, a.val = b + 1) → cosetBorelIndex H = upper a) := by
  let _ : PseudoMetricSpace G := pseudoMetrizableSpacePseudoMetric _
  let _ : MeasurableSpace G := borel G
  let _ : BorelSpace G := ⟨rfl⟩
  obtain ⟨hExact, hNoDual⟩ := soleckiSuccessor_difference_of_relative_difference H a hRank hDiff hNotSigma
  constructor
  · intro hs
    exact borelIndex_eq_half_of_exact_successor_difference H.borel_carrier a hs hExact hNoDual
  · intro hs
    exact borelIndex_eq_upper_of_exact_nonsuccessor_difference H.borel_carrier a hs hExact hNoDual

/-- At a zero or limit predecessor, relative Sigma2 gives the exact
additive class and its corresponding half index. -/
theorem soleckiSuccessor_exact_sigma_of_nonsuccessor_relative_sigma (H : PolishSubgroup G)
    (a : CountableOrdinal) (ha : a.val = 0 ∨ IsSuccLimit a.val)
    (hRank : soleckiRank H = a.val + 1) (hSmall : sourceInStageSigma H a 2) :
    cosetBorelIndex H = half a ∧ IsSigma G (successorRank a.val) (H.subgroup : Set G) ∧
      ¬ IsPi G (successorRank a.val) (H.subgroup : Set G) := by
  let _ : PseudoMetricSpace G := pseudoMetrizableSpacePseudoMetric _
  let _ : MeasurableSpace G := borel G
  let _ : BorelSpace G := ⟨rfl⟩
  have hNo : ¬ ∃ b : Ordinal.{0}, a.val = b + 1 := by
    rintro ⟨b, hb⟩
    rcases ha with h | h
    · have hPos : (0 : Ordinal.{0}) < b + 1 := (show 0 ≤ b from bot_le).trans_lt (lt_add_one b)
      rw [← hb, h] at hPos
      exact (lt_irrefl _) hPos
    · have hStrict := h.succ_lt (hb ▸ lt_add_one b)
      exact (lt_irrefl a.val) (by simpa only [succ_eq_add_one, ← hb] using hStrict)
  obtain ⟨hA, hP⟩ := isSigma_and_not_isPi_ambient_of_relative_sigmaTwo H a ha hSmall
    (soleckiPredecessor_ne_source H a hRank)
  exact ⟨borelIndex_eq_half_of_exact_nonsuccessor_sigma H.borel_carrier a hNo hA hP, hA, hP⟩

end Papers.ComplexityPolishSubgroups20261115
