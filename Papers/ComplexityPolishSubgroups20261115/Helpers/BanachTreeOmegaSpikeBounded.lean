module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachTreeOmegaSpikeExactNorm
public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachTreePolishStageModel
public import Papers.ComplexityPolishSubgroups20261115.TExampleBanachLimit
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

@[expose] public section

set_option autoImplicit false

namespace Papers.ComplexityPolishSubgroups20261115.BanachTree

open Set Filter Topology
open scoped Ordinal ENNReal

noncomputable section

local notation "sω" => spikeCofinalSystem
local notation "ωc" => spikeOmegaRank

/-- The finite stages occurring in the actual projective limit. -/
abbrev OmegaLowerRank := {δ : Ordinal.{0} // δ < spikeOmegaRank.val}

abbrev OmegaStageFamily (δ : OmegaLowerRank) :=
  NormedTreeStage spikeCofinalSystem (Z := ℝ) (α := spikeOmegaRank) δ.val

abbrev OmegaStageLp := lp OmegaStageFamily ∞

abbrev OmegaBoundedScalars := BoundedContinuousFunction ℕ ℝ

/-- The literal strict-before assignments with bounded lower-stage norms. -/
def OmegaBoundedBefore :=
  {x : OmegaSpikeBefore // ∃ C : ℝ, ∀ δ : OmegaLowerRank,
    prescribedNorm sω (beforeInclusion sω δ x) ≤ C}

/-- Embed the bounded projective assignments into the product with the sup norm. -/
def omegaBoundedStages (x : OmegaBoundedBefore) : OmegaStageLp := by
  let f (δ : OmegaLowerRank) : OmegaStageFamily δ := beforeInclusion sω δ x.val
  refine ⟨f, memℓp_infty ?_⟩
  obtain ⟨C, hC⟩ := x.property
  refine ⟨C, ?_⟩
  rintro _ ⟨δ, rfl⟩
  exact (allStage_norm sω δ.val (f δ)).trans_le (hC δ)

theorem omegaBoundedStages_injective : Function.Injective omegaBoundedStages := by
  intro x y h
  let δ : OmegaLowerRank := ⟨0, Ordinal.omega0_pos⟩
  have h0 := congrArg (fun z : OmegaStageLp ↦ z δ) h
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun z : OmegaStageFamily δ ↦ (show treeSpace sω 0 from z).val) h0

theorem omegaBoundedStages_dist (x y : OmegaBoundedBefore) :
    dist (omegaBoundedStages x) (omegaBoundedStages y) =
      ⨆ δ : OmegaLowerRank,
        prescribedNorm sω (differenceTree sω (beforeInclusion sω δ x.val)
          (beforeInclusion sω δ y.val)) := by
  rw [dist_eq_norm, lp.norm_eq_ciSup]
  congr 1 with δ
  rw [show (omegaBoundedStages x - omegaBoundedStages y) δ =
      (omegaBoundedStages x) δ - (omegaBoundedStages y) δ from congrFun
        (lp.coeFn_sub _ _) δ]
  exact (dist_eq_norm _ _).symm.trans
    (allStage_dist_eq_difference sω δ.val (beforeInclusion sω δ x.val) (beforeInclusion sω δ y.val))

theorem omegaBoundedScalars_abs_le (a : OmegaBoundedScalars) (k : ℕ) :
    |a k| ≤ ‖a‖ := by
  rw [← Real.norm_eq_abs]
  exact BoundedContinuousFunction.norm_coe_le_norm a k

/-- The same literal spikes with arbitrary bounded real coefficients. -/
def omegaBoundedSpikeMap (a : OmegaBoundedScalars) : OmegaBoundedBefore := by
  let x : OmegaSpikeBefore := ⟨omegaSpikeLeaves a, omegaSpike_mem_before a
    (norm_nonneg a) (omegaBoundedScalars_abs_le a)⟩
  refine ⟨x, ‖a‖, fun δ ↦ ?_⟩
  apply omegaSpike_prescribedNorm_le a _ rfl (norm_nonneg a)
  · exact fun k _ ↦ omegaBoundedScalars_abs_le a k
  · intro k
    exact (div_le_self (abs_nonneg _) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))).trans
      (omegaBoundedScalars_abs_le a k)

theorem omegaBoundedSpikeTop_zero (a : OmegaBoundedScalars) :
    omegaSpikeTopRow (omegaBoundedSpikeMap a).val = 0 :=
  funext (row_omegaSpike_root a)

theorem omegaBoundedSpike_prevNorm (a : OmegaBoundedScalars) :
    (⨆ δ : OmegaLowerRank, prescribedNorm sω
      (beforeInclusion sω δ (omegaBoundedSpikeMap a).val)) = ‖a‖ := by
  let n (δ : OmegaLowerRank) := prescribedNorm sω (beforeInclusion sω δ (omegaBoundedSpikeMap a).val)
  change (⨆ δ, n δ) = _
  let : Nonempty OmegaLowerRank := ⟨⟨0, Ordinal.omega0_pos⟩⟩
  have hN := (omegaBoundedSpikeMap a).property
  have hBound : ∀ δ : OmegaLowerRank, n δ ≤ ‖a‖ := by
    intro δ
    apply omegaSpike_prescribedNorm_le a _ rfl (norm_nonneg a)
    · exact fun k _ ↦ omegaBoundedScalars_abs_le a k
    · intro k
      exact (div_le_self (abs_nonneg _) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))).trans
        (omegaBoundedScalars_abs_le a k)
  refine le_antisymm (ciSup_le hBound) ?_
  have hBn : BddAbove (range n) := by
    refine ⟨‖a‖, ?_⟩
    rintro _ ⟨δ, rfl⟩
    exact hBound δ
  rw [BoundedContinuousFunction.norm_eq_iSup_norm]
  apply ciSup_le
  intro k
  let δ : OmegaLowerRank :=
    ⟨(spikeFiniteRank (k + 1)).val, Ordinal.natCast_lt_omega0 _⟩
  rw [Real.norm_eq_abs]
  refine (omegaSpike_prescribedNorm_ge_branch a _ rfl k (le_of_eq
    (congrArg Subtype.val (rank_omegaBranchRoot k)))).trans
    (le_ciSup hBn δ)

/-- On the bounded spike family the sup of all earlier norm distances is the
original ℓ∞ distance. -/
theorem omegaBoundedSpike_dist (a b : OmegaBoundedScalars) :
    dist (omegaBoundedStages (omegaBoundedSpikeMap a)) (omegaBoundedStages (omegaBoundedSpikeMap b)) =
      dist a b := by
  rw [omegaBoundedStages_dist, dist_eq_norm, ← omegaBoundedSpike_prevNorm (a - b)]
  congr 1 with δ
  congr 1
  apply Subtype.ext
  exact funext fun l ↦ (omegaSpikeValue_sub a b l.val).symm

end

end Papers.ComplexityPolishSubgroups20261115.BanachTree
