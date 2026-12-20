module

public import Papers.ComplexityPolishSubgroups20261115.Helpers.BanachTreeOmegaSpikeNorm

@[expose] public section

set_option autoImplicit false

namespace Papers.ComplexityPolishSubgroups20261115

open Set Filter Topology BanachTree
open scoped Ordinal OnePoint

noncomputable section

local notation "sω" => spikeCofinalSystem
local notation "ωc" => spikeOmegaRank
abbrev OmegaSpikeBefore :=
  beforeSpace spikeCofinalSystem (Z := ℝ) (α := spikeOmegaRank) spikeOmegaRank.val

local notation "X" => OmegaSpikeBefore

/-- The weighted root row on its finite coordinates. -/
def omegaSpikeTopRow (x : X) : ℕ → ℝ :=
  row sω x.val ((sω).root ωc)

/-- The simplified summable top-row subspace from the example. -/
def omegaSpikeSummableRows : Set X :=
  {x | Summable fun i ↦ ‖omegaSpikeTopRow x i‖}

/-- The simplified norm-null finite-variation top-row subspace from the example. -/
def omegaSpikeVariationRows : Set X :=
  {x | Tendsto (omegaSpikeTopRow x) atTop (𝓝 0) ∧
    Summable fun i ↦ ‖omegaSpikeTopRow x (i + 1) - omegaSpikeTopRow x i‖}

theorem omegaSpike_topRowFunction (a : OmegaSpikeCube) :
    rowFunction sω (omegaSpikeMap a).val ((sω).root ωc) = fun _ ↦ 0 := by
  have hRow : omegaSpikeTopRow (omegaSpikeMap a) = fun _ ↦ 0 :=
    funext (row_omegaSpike_root (omegaSpikeCoefficients a))
  have hRoot : nodeValue sω (omegaSpikeMap a).val ((sω).root ωc) = 0 := by
    rw [nodeValue_positive _ _ ((sω).root ωc)
      (show ((sω).level ((sω).root ωc)).val ≠ 0 from Ordinal.omega0_ne_zero)]
    change limUnder atTop (omegaSpikeTopRow (omegaSpikeMap a)) = _
    rw [hRow]
    exact tendsto_const_nhds.limUnder_eq
  funext i
  induction i using OnePoint.rec with
  | infty => exact hRoot
  | coe n => exact row_omegaSpike_root (omegaSpikeCoefficients a) n

/-- Example 11.11 for the specified fundamental sequence at ω. The continuous map
preserves the uniform predecessor norm, has zero weighted root row, and meets the
full rank-ω space precisely on the null-sequence trace of the cube. -/
theorem example_banach_limit :
    @Continuous OmegaSpikeCube X inferInstance (beforeTopology sω (ωc).val) omegaSpikeMap ∧
    (∀ a : OmegaSpikeCube,
      (⨆ j : {δ : Ordinal.{0} // δ < (ωc).val},
        prescribedNorm sω (beforeInclusion sω j (omegaSpikeMap a))) =
        (⨆ k, |omegaSpikeCoefficients a k|) ∧
      rowFunction sω (omegaSpikeMap a).val ((sω).root ωc) = (fun _ ↦ 0) ∧
      ((omegaSpikeMap a).val ∈ treeCarrier sω (ωc).val ↔
        Tendsto (omegaSpikeCoefficients a) atTop (𝓝 0))) ∧
    ∃ x : X, x ∈ omegaSpikeSummableRows ∧ x ∈ omegaSpikeVariationRows ∧
      x.val ∉ treeCarrier sω (ωc).val := by
  have hMem (a : OmegaSpikeCube) : (omegaSpikeMap a).val ∈ treeCarrier sω (ωc).val ↔
      Tendsto (omegaSpikeCoefficients a) atTop (𝓝 0) := by
    rw [← Nat.cofinite_eq_atTop]
    exact omegaSpike_mem_top_iff _ zero_le_one (omegaSpikeCoefficients_bound a)
  refine ⟨continuous_omegaSpikeMap, fun a ↦
    ⟨omegaSpike_predecessorNorm_iSup a, omegaSpike_topRowFunction a, hMem a⟩, ?_⟩
  let a : OmegaSpikeCube := fun _ ↦ ⟨1, by norm_num⟩
  have hRow : omegaSpikeTopRow (omegaSpikeMap a) = 0 :=
    funext (row_omegaSpike_root (omegaSpikeCoefficients a))
  refine ⟨omegaSpikeMap a, ?_, ?_, ?_⟩
  · unfold omegaSpikeSummableRows
    change Summable (fun i ↦ ‖omegaSpikeTopRow (omegaSpikeMap a) i‖)
    simp [hRow]
  · unfold omegaSpikeVariationRows
    change Tendsto (omegaSpikeTopRow (omegaSpikeMap a)) atTop (𝓝 0) ∧ _
    constructor
    · rw [hRow]
      exact tendsto_const_nhds
    · change Summable (fun i ↦
        ‖omegaSpikeTopRow (omegaSpikeMap a) (i + 1) - omegaSpikeTopRow (omegaSpikeMap a) i‖)
      simp [hRow]
  · intro h
    have hBad : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) := (hMem a).mp h
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hBad)

end

end Papers.ComplexityPolishSubgroups20261115
